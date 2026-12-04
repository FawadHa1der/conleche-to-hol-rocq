"""Root-gated one-shot preparation of the frozen prefix1713 V3 recipe.

No execution on import. Requires an external exact-buffer preimport guard.
This wrapper does not execute dependency, compiler or kernel commands itself.
"""
import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import traceback
import types

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
PLAN=CLOUD/'failed-main-prefix1713-preparation-launch-candidate-v3.json'
PLAN_SHA='fc0a88924b5a3b0a0df8e4e660df63f45067ce9cd252982b87a80183b8a514a0'
ROOT_RECIPE_REVIEW=CLOUD/'failed-main-prefix1713-root-launch-candidate-review-v3.json'
ROOT_RECIPE_REVIEW_SHA='882da03661aa844dee01f505d431983890f48330fe40f5d242bfe1252f8cdb47'
OUT=CLOUD/'evidence/failed-main-prefix1713-preparation-actual-v3'
BUILD=Path('/workspace/.proof-native/worker-count-decision-prefix1713-v3')
EVIDENCE=Path('/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v3-evidence')
LOG=Path('/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v3.log')
GIB=1024**3
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
HELPER_PINS={'linux_job.py':RUNNER_SHA,
             'hol_remaining100_snapshot_v2.py':'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'}


def strict_json_loads(data):
    """Reject ambiguous objects and every nonfinite number at every depth."""
    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('duplicate JSON object key: ' + key)
            result[key] = value
        return result
    def no_constant(token):
        raise ValueError('nonfinite JSON constant: ' + token)
    def finite_float(token):
        value = float(token)
        if not math.isfinite(value):
            raise ValueError('nonfinite JSON numeric value: ' + token)
        return value
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=no_constant, parse_float=finite_float)

def same_json(left, right):
    """JSON structural equality without bool/int/float coercion."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(same_json(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(same_json(a, b) for a, b in zip(left, right))
    return left == right

def require(value, message):
    if not value:
        raise ValueError(message)

def integer(value, name, expected=None, positive=False):
    require(type(value) is int and value >= (1 if positive else 0), 'invalid integer '+name)
    require(expected is None or value == expected, 'wrong integer '+name)
    return value

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def timestamp(text):
    require(type(text) is str, 'timestamp is not text')
    value = datetime.datetime.fromisoformat(text)
    require(value.utcoffset() == datetime.timedelta(0), 'timestamp is not UTC')
    return value

def fresh(paths):
    for path in paths:
        require(not os.path.lexists(path), 'fresh absent destination required: '+str(path))

def save(name, value):
    with (OUT/name).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())

class GroupScanRefusal(ValueError):
    """Carry the complete rejected finite observation to the outer recorder."""
    def __init__(self, report):
        super().__init__('prior process group present or incomplete/invalid process observation')
        self.report = report

def parse_fresh_proc_stat(name, raw):
    """Pure Linux stat decoder; comm may contain spaces, newlines or ')'."""
    require(type(name) is str and re.fullmatch(r'[1-9][0-9]*', name) is not None,
            'noncanonical process entry PID')
    require(type(raw) is str, 'raw stat must be text')
    payload = raw[:-1] if raw.endswith('\n') else raw
    header, separator, tail = payload.rpartition(') ')
    require(bool(separator), 'missing stat comm delimiter')
    raw_pid, opening, comm = header.partition(' (')
    require(bool(opening) and raw_pid == name, 'raw stat PID differs from process entry')
    fields = tail.split(' ')
    require(len(fields) >= 50, 'incomplete Linux stat fields')
    require(len(fields[0]) == 1 and fields[0] in 'RSDZTtXxKWPI', 'invalid Linux process state')
    require(all(re.fullmatch(r'-?[0-9]+', token) is not None for token in fields[1:]),
            'invalid numeric Linux stat field')
    values = [int(token) for token in fields[1:]]
    require(all(values[index] >= 0 for index in (0,1,2,18)),
            'negative ppid/pgrp/session/start_ticks')
    return {'pid':int(name),'pgrp':values[1],'start_ticks':values[18],
            'state':fields[0],'raw_stat':raw}

def scan_groups(leaders, proc=Path('/proc')):
    groups = {integer(leader['pgrp'],'prior process group',positive=True) for leader in leaders}
    report = {'started_utc':utc(),'groups':sorted(groups),'observations':[],'members':[],'errors':[],'disappeared':[]}
    try:
        entries = list(proc.iterdir())
    except Exception as error:
        entries = []
        report['errors'].append({'pid':None,'entry_name':None,'error':str(error)})
    seen = set()
    for path in entries:
        if not path.name.isdigit():continue
        pid = None
        raw = None
        try:
            require(re.fullmatch(r'[1-9][0-9]*', path.name) is not None, 'noncanonical process entry PID')
            pid = int(path.name)
            require(pid not in seen, 'duplicate process entry PID')
            seen.add(pid)
            raw = (path/'stat').read_text()
            row = parse_fresh_proc_stat(path.name, raw)
            report['observations'].append(row)
            if row['pgrp'] in groups:report['members'].append(row)
        except (FileNotFoundError,ProcessLookupError):report['disappeared'].append(pid)
        except Exception as error:report['errors'].append({'pid':pid,'entry_name':path.name,'error':str(error),
            'raw_stat':raw if type(raw) is str else None,'raw_type':type(raw).__name__})
    report['finished_utc']=utc()
    if report['members'] or report['errors'] or report['disappeared'] or not report['observations']:
        raise GroupScanRefusal(report)
    return report

def parse_proc_stat(raw, expected_pid):
    """Linux stat fields; validate the header and every numeric token first."""
    integer(expected_pid, 'observed process pid', positive=True)
    require(type(raw) is str and '\x00' not in raw, 'invalid stat bytes')
    opening = raw.find(' (')
    closing = raw.rfind(') ')
    require(opening > 0 and closing > opening+1, 'invalid stat command framing')
    header = raw[:opening]
    require(re.fullmatch(r'[1-9][0-9]*', header) is not None and int(header)==expected_pid, 'stat/header process pid differs')
    fields = raw[closing+2:].split()
    require(len(fields) >= 50 and fields[0] in set('RSDZTWtXxKWPI') and len(fields[0])==1, 'invalid stat state/field count')
    require(all(re.fullmatch(r'-?[0-9]+', value) is not None for value in fields[1:]), 'invalid numeric stat field')
    ppid, pgrp, start = int(fields[1]), int(fields[2]), int(fields[19])
    require(ppid>=0 and pgrp>=0 and int(fields[3])>=0 and start>=0, 'invalid stat identity domain')
    return {'pid':expected_pid,'ppid':ppid,'pgrp':pgrp,'start_ticks':start,'state':fields[0],'raw_stat':raw}

def validate_leader(leader):
    require(type(leader) is dict and set(leader)=={'pid','pgrp','ppid','rss_bytes','start_ticks','state'}, 'wrong receipt leader fields')
    for key in ('pid','pgrp','start_ticks'): integer(leader[key], 'receipt leader '+key, positive=True)
    for key in ('ppid','rss_bytes'): integer(leader[key], 'receipt leader '+key)
    require(leader['pid']==leader['pgrp'] and type(leader['state']) is str and len(leader['state'])==1 and leader['state'] in set('RSDZTWtXxKWPI'), 'invalid leader group/state')
    return leader

def validate_absence(absence, leaders, expected_count):
    """Hash-pinned historical rows must also agree with their raw observations."""
    for leader in leaders: validate_leader(leader)
    for name in ('members','errors','disappeared'):
        require(same_json(absence[name],[]), 'incomplete recorded absence: '+name)
    rows = absence['observations']
    require(type(rows) is list and len(rows)==expected_count, 'wrong recorded observation count')
    seen = set(); groups = {leader['pgrp'] for leader in leaders}
    for row in rows:
        require(type(row) is dict and set(row) in ({'pid','pgrp','start_ticks','state','raw_stat'}, {'pid','ppid','pgrp','start_ticks','state','raw_stat'}), 'wrong recorded process fields')
        parsed = parse_proc_stat(row['raw_stat'], row['pid'])
        require(same_json(row,{key:parsed[key] for key in row}), 'raw/structured process observation differs')
        require(row['pid'] not in seen, 'duplicate process observation')
        require(row['pgrp'] not in groups, 'recorded predecessor member present')
        seen.add(row['pid'])

def prefix_timestamp(text):
    if type(text) is str and re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2} UTC',text):
        return datetime.datetime.strptime(text,'%Y-%m-%d %H:%M:%S UTC').replace(tzinfo=datetime.timezone.utc)
    return timestamp(text)

def false_flags(*records):
    for record in records:
        require(record['proof_acceptance'] is False and record['full_port_complete'] is False,'scheduling record claims acceptance')

def leader_union(*groups):
    rows={}
    for group in groups:
        require(type(group) is list,'leader vector is not a list')
        for leader in group:
            validate_leader(leader)
            pid=leader['pid']
            require(pid not in rows,'duplicate leader across scheduling groups')
            rows[pid]=leader
    return rows

def exact_leaders(observed, expected):
    left=leader_union(observed);right=leader_union(expected)
    require(same_json(left,right),'recorded leader union differs')

def descriptor(snapshot, value):
    require(type(value) is dict and set(value)=={'path','sha256'},'wrong root-gate descriptor')
    require(type(value['path']) is str and Path(value['path']).is_absolute(),'root-gate path not absolute')
    require(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}',value['sha256']) is not None,'root-gate digest invalid')
    return snapshot.json(value['path'],value['sha256'])

def canonical_gate_path(snapshot, path):
    require(type(path)is str and Path(path).is_absolute() and str(Path(path))==path and '..'not in Path(path).parts,
            'root gate must have a canonical absolute lexical spelling')
    lexical=Path(path);root=CLOUD/'evidence'
    require(lexical.is_relative_to(root) and lexical!=root,'root gate must be inside repository evidence')
    for parent in reversed(lexical.parents):
        require(stat.S_ISDIR(parent.lstat().st_mode) and not parent.is_symlink() and parent.resolve(strict=True)==parent,
                'root gate ancestor must be a real canonical directory')
    leaf=lexical.lstat()
    require(stat.S_ISREG(leaf.st_mode) and leaf.st_nlink==1 and lexical.resolve(strict=True)==lexical,
            'root gate must be an exclusive regular canonical file')
    _,canonical=snapshot.bind(lexical)
    require(canonical==lexical,'root gate alias refused')
    return lexical

def runtime_guard():
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and
            sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized Python -I -B required')
    require(type(globals().get('_EXACT_BUFFER_GUARD')) is dict, 'external exact-buffer preimport guard required')
    for name, value in os.environ.items():
        require(not value or not (name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE',
                'COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or
                name.startswith(('LD_','DYLD_'))), 'active runtime override: '+name)

def load_runtime_helpers():
    """Load only exact checked buffers, never import an unchecked source path."""
    global Snapshot, linux_job
    runtime_guard()
    modules = {}
    for name, digest in HELPER_PINS.items():
        path = CLOUD / name
        content = path.read_bytes()
        require(hashlib.sha256(content).hexdigest() == digest, 'runtime helper changed: '+name)
        require(_EXACT_BUFFER_GUARD['helper_sha256'].get(str(path)) == digest, 'external helper guard differs')
        module = types.ModuleType('_prefix_preparation_' + path.stem)
        module.__file__ = str(path)
        exec(compile(content, str(path), 'exec', dont_inherit=True, optimize=0), module.__dict__)
        modules[name] = module
    Snapshot = modules['hol_remaining100_snapshot_v2.py'].Snapshot
    linux_job = modules['linux_job.py']

def exact_keys(value, keys, label):
    require(type(value) is dict and set(value) == set(keys), 'wrong '+label+' fields')

def known_boundary(snapshot, plan):
    """Replay only the pinned repository metadata for preservation2664."""
    boundary = plan['scheduling_predecessor']
    require(boundary['session_id'] == 2664 and boundary['group_count'] == 124 and
            boundary['raw_observation_count'] == 189, 'wrong frozen scheduling boundary')
    for ref in boundary['controls'].values(): snapshot.file(ref['path'], ref['sha256'])
    rows = {name: descriptor(snapshot, ref) for name, ref in boundary['controls'].items() if name.endswith('.json')}
    collection, outcome = rows['outer-session-collection.json'], rows['outer-outcome.json']
    terminal, absence = rows['root-terminal-observation.json'], rows['post-terminal-group-absence.json']
    receipt, initial = rows['raw-preservation-attempt/receipt.json'], rows['raw-preservation-attempt/request.json']
    require(collection['schema'] == 'promotion_generation3_preservation_outer_session_collection_v1' and
            outcome['schema'] == 'promotion_generation3_preservation_outer_outcome_v1', 'wrong boundary schemas')
    require(collection['tool'] == 'write_stdin', 'boundary terminal was not collected')
    for value in (collection['session_id'], collection['arguments']['session_id'], terminal['session_id']):
        integer(value, 'boundary session', expected=2664)
    returned = collection['tool_result']
    for value in (returned['exit_code'], outcome['outer_exit_code'], terminal['outer_exit_code'], receipt['exit_code']):
        integer(value, 'boundary exit', expected=0)
    require(type(returned['chunk_id']) is str and returned['chunk_id'], 'missing boundary terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0 <= returned['wall_time_seconds'] < float('inf'), 'invalid boundary collection duration')
    require(same_json(strict_json_loads(returned['output']), outcome), 'boundary collection/outcome differs')
    require(receipt['status'] == outcome['runner_status'] == 'command_passed_not_proof_accepted' and
            receipt['failure'] is None and receipt['runner_sha256'] == RUNNER_SHA, 'wrong boundary runner terminal')
    identity = {'path':str(Path(outcome['attempt'])/'receipt.json'),
                'sha256':boundary['controls']['raw-preservation-attempt/receipt.json']['sha256']}
    require(same_json(terminal['receipt'], identity) and same_json(absence['receipt'], identity) and
            same_json(boundary['last_receipt_identity'], identity) and outcome['receipt_sha256'] == identity['sha256'], 'boundary receipt identity differs')
    require(same_json(receipt['command'], outcome['command_argv']) and
            same_json(receipt['leader'], absence['leader']) and same_json(receipt['leader'], boundary['last_leader']), 'boundary command/leader differs')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(initial[key], receipt[key]), 'boundary request/receipt differs: '+key)
    require(initial['status'] == 'not_started' and initial['exit_code'] is None and initial['failure'] is None, 'boundary initial request differs')
    for name, digest in receipt['evidence_files'].items():
        require(Path(name).name == name and boundary['controls']['raw-preservation-attempt/'+name]['sha256'] == digest, 'boundary raw evidence differs')
    leaders = absence['leaders']; require(len(leader_union(leaders)) == 124, 'baseline must have124 distinct groups')
    require(receipt['leader'] in leaders, 'last boundary leader missing')
    validate_absence(absence, leaders, 189)
    require(same_json(absence['groups'], sorted(row['pgrp'] for row in leaders)), 'baseline group vector differs')
    launcher_pid = integer(boundary['recorded_launcher_pid'], 'boundary launcher', positive=True)
    require(absence['launcher_pid'] == launcher_pid and absence['launcher_pid_absent'] is True and
            all(row['pid'] != launcher_pid for row in absence['observations']), 'boundary launcher not absent')
    times = [receipt['finished_utc'], outcome['finished_utc'], collection['recorded_utc'], absence['started_utc'], absence['finished_utc'], terminal['recorded_utc']]
    times = [timestamp(value) for value in times]
    require(times == sorted(times), 'boundary chronology differs')
    require(terminal['whole_generation_preservation_verified'] is True and terminal['usable_as_origin'] is False, 'boundary is preservation only')
    false_flags(collection, outcome, terminal, absence, receipt, initial)
    return {'leaders':leaders, 'required_absent_pids':[launcher_pid],
            'latest_absence_finished':absence['finished_utc'], 'collection_utc':collection['recorded_utc']}

def root_precommand_refusal(snapshot, job, collection, outcome):
    """No receipt is allowed only for an explicitly diagnosed root refusal."""
    require(job['exit_code'] == 1 and job['unrecorded_child_group_identity'] is True, 'zero receipts require a failed unrecorded pre-command job')
    diagnosis = descriptor(snapshot, job['root_precommand_refusal'])
    fields = {'schema','issuer','session_id','collection','outcome','launcher_pid','actual_command_count',
              'zero_actual_commands','unrecorded_child_group_identity','all_command_receipts_listed',
              'reason','recorded_utc','proof_acceptance','full_port_complete'}
    exact_keys(diagnosis, fields, 'root pre-command diagnosis')
    require(diagnosis['schema'] == 'prefix1713_root_precommand_refusal_v1' and diagnosis['issuer'] == 'root', 'explicit root pre-command diagnosis required')
    integer(diagnosis['session_id'], 'diagnosed session', expected=job['session_id'])
    integer(diagnosis['launcher_pid'], 'diagnosed launcher', expected=job['launcher_pid'])
    integer(diagnosis['actual_command_count'], 'actual guarded command count', expected=0)
    require(diagnosis['zero_actual_commands'] is True and diagnosis['unrecorded_child_group_identity'] is True and
            diagnosis['all_command_receipts_listed'] is True, 'root did not diagnose zero actual commands')
    require(same_json(diagnosis['collection'], job['collection']) and same_json(diagnosis['outcome'], job['outcome']), 'diagnosis terminal anchors differ')
    require(type(diagnosis['reason']) is str and bool(diagnosis['reason'].strip()), 'root refusal reason required')
    require(prefix_timestamp(collection['recorded_utc']) <= timestamp(diagnosis['recorded_utc']), 'diagnosis predates collected terminal')
    false_flags(diagnosis)
    return timestamp(diagnosis['recorded_utc'])

def root_scheduling_gate(snapshot, plan, path, digest, previous):
    require(type(digest) is str and re.fullmatch('[0-9a-f]{64}', digest), 'root scheduling SHA required')
    path = canonical_gate_path(snapshot, path)
    gate = snapshot.json(path, digest)
    fields = {'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc',
              'recipe','launcher','outer_source_clearance','command_argv','resource_policy','destinations',
              'baseline_absence','intervening_jobs','fresh_root_absence','proof_acceptance','full_port_complete'}
    exact_keys(gate, fields, 'prefix preparation root gate')
    require(gate['schema'] == 'prefix1713_preparation_root_one_shot_gate_v3' and gate['issuer'] == 'root', 'root-issued preparation gate required')
    require(gate['one_shot'] is True and gate['serial_slot_assigned'] is True and gate['all_intervening_jobs_listed'] is True, 'one-shot root serial slot and complete job list required')
    require(same_json(gate['recipe'], {'path':str(PLAN),'sha256':PLAN_SHA}), 'gate selects another recipe')
    exact_keys(gate['launcher'], {'path','sha256'}, 'launcher descriptor')
    require(gate['launcher']['path'] == str(Path(__file__).absolute()) and
            same_json(gate['launcher'], _EXACT_BUFFER_GUARD['launcher']), 'gate/exact-buffer launcher identity differs')
    snapshot.file(__file__, gate['launcher']['sha256'])
    clearance = descriptor(snapshot, gate['outer_source_clearance'])
    require(clearance['schema'] == 'prefix1713_preparation_outer_root_source_review_v3' and
            clearance['source_review_passed'] is True and same_json(clearance['blocking_findings'], []) and
            same_json(clearance['launcher'], gate['launcher']) and same_json(clearance['recipe'], gate['recipe']) and
            clearance['actual_execution_authorized'] is False, 'separate outer-source root clearance required')
    false_flags(clearance)
    require(same_json(gate['command_argv'], plan['command_argv']) and same_json(gate['resource_policy'], plan['outer_policy']), 'gate command/resources differ')
    require(same_json(gate['destinations'], {'build':str(BUILD),'evidence':str(EVIDENCE),'log':str(LOG),'outer_evidence':str(OUT)}), 'gate destinations differ')
    baseline = plan['scheduling_predecessor']['controls']['post-terminal-group-absence.json']
    require(same_json(gate['baseline_absence'], baseline), 'gate baseline2664 differs')
    require(type(gate['intervening_jobs']) is list, 'later job list required')
    known_hol = snapshot.json(CLOUD/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json',
        '24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6')
    require(known_hol['schema'] == 'hol_remaining100_root_recorded_command_lower_bound_v1' and
            known_hol['session_id'] == 42729 and known_hol['actual_recorded_commands_at_least'] == 8 and
            len(known_hol['command_receipts']) == 8 and
            known_hol['partial_observation_not_terminal_collection_or_complete_receipt_list'] is True and
            known_hol['precommand_zero_receipt_description_incompatible_with_observed_history'] is True,
            'wrong root known HOL42729 command lower bound')
    false_flags(known_hol)
    known_refs = [{'path':row['path'],'sha256':row['sha256']} for row in known_hol['command_receipts']]
    require(len({row['path'] for row in known_refs}) == 8, 'known HOL receipts must be distinct')
    leaders = list(previous['leaders']); absent_pids = list(previous['required_absent_pids'])
    last = timestamp(previous['latest_absence_finished']); sessions = set(); receipt_paths = set()
    for job in gate['intervening_jobs']:
        fields = {'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs',
                  'unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed','root_precommand_refusal'}
        exact_keys(job, fields, 'intervening job')
        require(job['all_command_receipts_listed'] is True, 'root must enumerate every guarded-command receipt')
        session = integer(job['session_id'], 'later session', positive=True)
        require(session not in sessions and session != 2664, 'duplicate or baseline session in later list'); sessions.add(session)
        code = integer(job['exit_code'], 'later exit'); require(code in (0,1), 'later exit outside selected contract')
        collection = descriptor(snapshot, job['collection']); outcome = descriptor(snapshot, job['outcome'])
        require(collection['schema'] == job['collection_schema'] and outcome['schema'] == job['outcome_schema'], 'later terminal schema differs')
        integer(collection['session_id'], 'later collected session', expected=session)
        integer(collection['arguments']['session_id'], 'later collection argument', expected=session)
        require(collection['tool'] == 'write_stdin', 'later terminal must be explicitly collected')
        returned = collection['tool_result']
        integer(returned['exit_code'], 'later collected exit', expected=code); integer(outcome['outer_exit_code'], 'later outcome exit', expected=code)
        require(type(returned['chunk_id']) is str and returned['chunk_id'], 'later terminal chunk absent')
        require(type(returned['wall_time_seconds']) in (int,float) and 0 <= returned['wall_time_seconds'] < float('inf'), 'invalid later collection duration')
        require(same_json(strict_json_loads(returned['output']), outcome), 'exact later terminal output differs')
        require(last <= timestamp(outcome['started_utc']) <= timestamp(outcome['finished_utc']) <= prefix_timestamp(collection['recorded_utc']), 'later terminal chronology differs')
        last = prefix_timestamp(collection['recorded_utc']); false_flags(collection, outcome)
        integer(job['launcher_pid'], 'later launcher PID', positive=True); absent_pids.append(job['launcher_pid'])
        require(type(job['receipt_refs']) is list and type(job['unrecorded_child_group_identity']) is bool, 'wrong later receipt identity types')
        if session == 42729:
            require(len(job['receipt_refs']) >= 8 and job['unrecorded_child_group_identity'] is False and
                    job['root_precommand_refusal'] is None, 'HOL42729 has at least eight actual commands; complete receipts required')
            require(all(ref in job['receipt_refs'] for ref in known_refs), 'known actual HOL42729 receipts omitted or substituted')
        if job['receipt_refs']:
            require(job['unrecorded_child_group_identity'] is False and job['root_precommand_refusal'] is None, 'recorded job cannot be an unrecorded refusal')
            for ref in job['receipt_refs']:
                receipt = descriptor(snapshot, ref)
                require(ref['path'] not in receipt_paths, 'duplicate later receipt'); receipt_paths.add(ref['path'])
                integer(receipt['schema'], 'later runner schema', expected=1); integer(receipt['exit_code'], 'later runner exit')
                require(receipt['runner_sha256'] == RUNNER_SHA and receipt['scope'] == 'command execution evidence only', 'wrong later runner scope')
                require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped') and
                        ((receipt['exit_code'] == 0) == (receipt['status'] == 'command_passed_not_proof_accepted')), 'later receipt is not consistently terminal')
                require(timestamp(outcome['started_utc']) <= timestamp(receipt['started_utc']) <= timestamp(receipt['finished_utc']) <= timestamp(outcome['finished_utc']), 'later receipt chronology differs')
                if session == 42729:
                    for known in known_hol['command_receipts']:
                        if known['path'] == ref['path']:
                            require(all(same_json(receipt[key],known[key]) for key in ('command','leader','started_utc','finished_utc')),
                                    'known actual HOL42729 receipt metadata changed')
                validate_leader(receipt['leader']); leaders.append(receipt['leader']); false_flags(receipt)
        else:
            last = root_precommand_refusal(snapshot, job, collection, outcome)
    require(42729 in sessions, 'current HOL42729 must be collected before preparation')
    leader_union(leaders)
    absence = descriptor(snapshot, gate['fresh_root_absence'])
    require(absence['schema'] == 'prefix1713_preparation_root_one_shot_absence_v3', 'wrong fresh root absence schema')
    exact_leaders(absence['leaders'], leaders)
    require(type(absence['observations']) is list and bool(absence['observations']), 'empty fresh root absence')
    validate_absence(absence, leaders, len(absence['observations']))
    require(same_json(absence['groups'], sorted(row['pgrp'] for row in leaders)), 'fresh root group union differs')
    require(all(row['pid'] not in absent_pids for row in absence['observations']), 'prior launcher remains in root absence')
    require(last <= timestamp(absence['started_utc']) <= timestamp(absence['finished_utc']) <= timestamp(gate['issued_utc']), 'root gate precedes collected terminal/diagnosis/absence')
    false_flags(gate, absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],
            'intervening_sessions':sorted(sessions),'guarded_receipt_count':len(receipt_paths),
            'leaders':leaders,'required_absent_pids':absent_pids,'proof_acceptance':False,'full_port_complete':False,
            'scope':'Root attests complete later-job and receipt enumeration; this gate assigns only one preparation slot.'}

def canonical_fresh_parent(path, snapshot):
    require(type(path) is Path or isinstance(path, Path), 'destination must be a Path')
    require(path.is_absolute() and '..' not in path.parts, 'absolute fresh destination required')
    for parent in reversed(path.parents):
        value = parent.lstat()
        require(stat.S_ISDIR(value.st_mode) and not parent.is_symlink() and parent.resolve(strict=True) == parent,
                'fresh destination has aliased/non-directory ancestor: '+str(parent))
    snapshot.bind(path.parent)
    fresh((path,))

def preflight(snapshot, gate_path, gate_sha):
    runtime_guard()
    plan = snapshot.json(PLAN, PLAN_SHA)
    review = snapshot.json(ROOT_RECIPE_REVIEW, ROOT_RECIPE_REVIEW_SHA)
    require(review['source_review_passed'] is True and same_json(review['blocking_findings'], []) and
            review['execution_authorization'] is False and review['separate_outer_source_review_required'] is True, 'root recipe clearance differs')
    false_flags(review)
    for path, digest in review['checked_files'].items(): snapshot.file(path, digest)
    for name, digest in HELPER_PINS.items(): snapshot.file(CLOUD/name, digest)
    for path, digest in plan['expected_input_sha256_except_self'].items(): snapshot.file(path, digest)
    require(plan['runner_input_paths'] == sorted([*plan['expected_input_sha256_except_self'], str(PLAN)]) and
            len(plan['runner_input_paths']) == 74 and len(plan['command_argv']) == 198 and
            len(plan['runner_expected_output_paths']) == 8, 'literal preparation vector differs')
    require(plan['build'] == str(BUILD) and plan['outer_evidence'] == str(EVIDENCE) and plan['outer_log'] == str(LOG) and
            plan['outer_launch_evidence'] == str(OUT), 'frozen preparation destinations differ')
    require(plan['outer_policy']['rss_cap_bytes'] == 2*GIB and plan['outer_policy']['reserve_bytes'] == 7*GIB and
            plan['outer_policy']['timeout_seconds'] == 1800 and plan['outer_policy']['minimum_measured_admission_bytes'] == 9*GIB,
            'preparation resources changed')
    require(plan['new_request_sha256'] is None and plan['new_preflight_sha256'] is None and
            plan['actual_execution'] is False and plan['actual_preparation'] is False and plan['launchable'] is False,
            'source recipe must remain inert and unmodified')
    require(Path(sys.executable).resolve(strict=True) == Path(plan['python']['path']), 'actual interpreter differs')
    snapshot.file(plan['python']['path'], plan['python']['sha256'])
    require(linux_job.DEFAULT_LOCK == Path(plan['shared_lock']), 'shared lock differs')
    previous = known_boundary(snapshot, plan)
    gate = root_scheduling_gate(snapshot, plan, gate_path, gate_sha, previous)
    for path in (BUILD, EVIDENCE, LOG): canonical_fresh_parent(path, snapshot)
    # OUT was exclusively created by main, and every ancestor was checked first.
    snapshot.bind(OUT)
    memory = linux_job.memory_sample()
    require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes'] >= 9*GIB, 'actual headroom below9GiB')
    disks = {str(root):shutil.disk_usage(root).free for root in (ROOT, BUILD.parent)}
    require(all(type(value) is int and value >= 4*GIB for value in disks.values()), 'actual free disk below4GiB')
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    observations = snapshot.finish()
    # No source/provenance/resource callbacks follow the terminal snapshot.
    groups = scan_groups(gate['leaders'])
    if any(row['pid'] in gate['required_absent_pids'] for row in groups['observations']):
        groups['errors'].append({'error':'prior launcher PID remains'}); raise GroupScanRefusal(groups)
    return plan, environment, {'schema':'prefix1713_preparation_outer_preflight_v3','recorded_utc':utc(),
        'recipe':{'path':str(PLAN),'sha256':PLAN_SHA},'checked_inputs':snapshot.files,'terminal_observations':observations,
        'root_scheduling_gate':gate,'prior_group_scan':groups,'memory':memory,'minimum_headroom_bytes':9*GIB,
        'disk_free_bytes':disks,'minimum_disk_bytes':4*GIB,'command_argv':plan['command_argv'],
        'resource_policy':plan['outer_policy'],'outer_outputs_are_only_eight_control_files':True,
        'complete_lineage_archive_copy_and_snapshot_validation_delegated_to_pinned_producer':True,
        'complete_independent_preparation_audit_required_before_execute':True,
        'kernel_executed':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}

def main():
    runtime_guard(); load_runtime_helpers()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root-scheduling-gate', required=True)
    parser.add_argument('--root-scheduling-gate-sha256', required=True)
    args = parser.parse_args()
    initial = Snapshot()
    for path in (BUILD, EVIDENCE, LOG, OUT): canonical_fresh_parent(path, initial)
    initial.finish()
    OUT.mkdir(exist_ok=False)
    save('launch-start.json', {'schema':'prefix1713_preparation_outer_start_v3','recorded_utc':utc(),'launcher_pid':os.getpid(),
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,
        'proof_acceptance':False,'full_port_complete':False})
    started = utc(); child_exit = None; plan = None
    try:
        plan, environment, record = preflight(Snapshot(), args.root_scheduling_gate, args.root_scheduling_gate_sha256)
        save('preflight.json', record); fresh((BUILD, EVIDENCE, LOG))
        with LOG.open('x') as stream:
            child_exit = subprocess.call(plan['command_argv'], cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, env=environment)
            stream.flush(); os.fsync(stream.fileno())
        integer(child_exit, 'preparation runner exit')
        outer_exit = child_exit
        status = 'preparation_exited_zero_full_audit_still_required' if child_exit == 0 else 'preparation_failed'
    except BaseException as error:
        outer_exit = 1; status = 'outer_refused_or_failed'
        save('launch-failure.json', {'schema':'prefix1713_preparation_outer_failure_v3','recorded_utc':utc(),
            'exception':traceback.format_exc(),'preparation_runner_exit_code':child_exit,
            'prior_group_scan':error.report if isinstance(error,GroupScanRefusal) else None,
            'proof_acceptance':False,'full_port_complete':False})
    outcome = {'schema':'prefix1713_preparation_outer_outcome_v3','started_utc':started,'finished_utc':utc(),
        'status':status,'outer_exit_code':outer_exit,'preparation_runner_exit_code':child_exit,'outer_log':str(LOG),
        'command_argv':None if plan is None else plan['command_argv'],'recipe_sha256':PLAN_SHA,
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,
        'complete_independent_preparation_audit_required_before_execute':True,
        'kernel_executed':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json', outcome); print(json.dumps(outcome,allow_nan=False), flush=True)
    raise SystemExit(outer_exit)

if __name__ == '__main__':
    main()
