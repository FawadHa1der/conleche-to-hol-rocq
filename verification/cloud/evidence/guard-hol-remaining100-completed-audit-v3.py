"""Frozen source-only candidate: exact-buffer invocation of unchanged HOL100 auditor.

Main is for a future root-assigned completed-audit slot. This file is not a
producer, proof compiler, runtime replay, resource runner or gate issuer.
"""
import argparse
import datetime
import hashlib
import json
import shutil
import os
from pathlib import Path
import re
import stat
import sys
import types

ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/hol-linux-remaining100-v3')
EVIDENCE=Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v3')
OUT=CLOUD/'evidence/hol-remaining100-completed-audit-actual-v3'
REPORT=OUT/'completed-audit.json'
RECIPE=CLOUD/'hol-remaining100-completed-audit-launch-recipe-v3.json'
LOWER=CLOUD/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'
LOWER_SHA='24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'
BASE_GATE=CLOUD/'evidence/hol-remaining100-root-activation-v6/one-shot-gate.json'
BASE_GATE_SHA='414133270176cb4ad1df0160b34c034083b4a2448847412aca60e5516b59d481'
PYTHON=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
PLAN_SHA='ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1'
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
AUDITOR='review_hol_remaining100_v3'
AUDITOR_SHA='20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69'
# Generated once from the already root-cleared repository source closure.
PURE_PINS = {'hol_remaining100_snapshot_v2': '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa', 'hol_export_ownership_v1': '313a625d7a0d6830925ed303e4863b0e58c0c4d90e5bd630e5716bfe8097c41e', 'hol_remaining100_contract_v1': '1dd1ec0a0e8a04d1028ba4d528bee03c079ac7d457d80f814fedaeb39e3e2d23', 'hol_remaining100_toolchain_frame_v1': '634c000c85c75f7e88e9df2b8f2fa572ee371eccfad0513868dd3b1f496820eb', 'hol_remaining100_evidence_v3': 'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a', 'review_hol_remaining100_v3': '20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69'}
LOAD_ORDER=('hol_remaining100_snapshot_v2','hol_export_ownership_v1','hol_remaining100_contract_v1','hol_remaining100_toolchain_frame_v1','hol_remaining100_evidence_v3')
POLICY={'timeout_seconds':3600,'rss_cap_bytes':2147483648,'reserve_bytes':7516192768,'sampling_seconds':0.1}


PURE_PINS['linux_job'] = RUNNER_SHA
LOAD_ORDER = (*LOAD_ORDER, 'linux_job')
ADMISSION_SCOPE='independent_read_only_completed_auditor_only'
ADMISSION=OUT/'admission.json'
PRODUCER_PLAN=CLOUD/'remaining100-linux-plan-v3.json'
PRODUCER_LAUNCHER=CLOUD/'evidence/launch-hol-remaining100-actual-v6.py'
PRODUCER_LAUNCHER_SHA='e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8'
ORIGINAL_SESSION_START=CLOUD/'evidence/hol-remaining100-actual-launch-v6/outer-session-start.json'
PERSISTED_OUTCOME=CLOUD/'evidence/hol-remaining100-actual-launch-v6/outer-outcome.json'
MISSING_COLLECTION=CLOUD/'evidence/hol-remaining100-reconnect-v1/tool-recovery-observations.json'
RECOVERY_CERTIFICATE=CLOUD/'evidence/hol-remaining100-reconnect-v2/root-recovered-session.json'

def require(value,message):
    if not value:raise ValueError(message)

def integer(value,name,positive=False):
    require(type(value)is int and value>=(1 if positive else 0),'invalid integer '+name)
    return value

def timestamp(value):
    require(type(value)is str,'timestamp must be text')
    value=datetime.datetime.fromisoformat(value)
    require(value.utcoffset()==datetime.timedelta(0),'UTC timestamp required')
    return value

def missing_collection_timestamp(value):
    """Only the clock tool's retained missing-session record uses this format."""
    require(type(value) is str and re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2} UTC', value) is not None,
            'missing-session timestamp must use canonical YYYY-MM-DD HH:MM:SS UTC')
    parsed = datetime.datetime(int(value[0:4]), int(value[5:7]), int(value[8:10]),
                               int(value[11:13]), int(value[14:16]), int(value[17:19]),
                               tzinfo=datetime.timezone.utc)
    canonical = (f'{parsed.year:04d}-{parsed.month:02d}-{parsed.day:02d} '
                 f'{parsed.hour:02d}:{parsed.minute:02d}:{parsed.second:02d} UTC')
    require(canonical == value, 'noncanonical missing-session UTC timestamp')
    return parsed

def regular_bytes(path,expected):
    """Canonical ancestors plus one no-follow regular descriptor; no import yet."""
    path=Path(path)
    require(path.is_absolute() and str(path)==str(Path(str(path))) and '..'not in path.parts,'canonical absolute input')
    def ident(st):return (st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    parents={}
    for p in reversed(path.parents):
        st=p.lstat();require(stat.S_ISDIR(st.st_mode) and p.resolve(strict=True)==p,'real canonical source ancestor')
        parents[p]=(st.st_dev,st.st_ino,st.st_mode,st.st_nlink)
    before=path.lstat();require(stat.S_ISREG(before.st_mode)and before.st_nlink==1,'exclusive regular source input')
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    try:
        require(ident(before)==ident(os.fstat(fd)),'source changed before read')
        chunks=[]
        while True:
            block=os.read(fd,1024*1024)
            if not block:break
            chunks.append(block)
        require(ident(before)==ident(os.fstat(fd)),'source changed during read')
    finally:os.close(fd)
    require(ident(before)==ident(path.lstat()),'source changed after read')
    for p,old in parents.items():
        st=p.lstat();require(old==(st.st_dev,st.st_ino,st.st_mode,st.st_nlink)and p.resolve(strict=True)==p,'source ancestor changed')
    content=b''.join(chunks)
    require(hashlib.sha256(content).hexdigest()==expected,'wrong source bytes '+str(path))
    return content

def load_pure_buffers(buffers):
    """No sys.path insertion and no filesystem reload of checked local code."""
    require(set(buffers)==set(PURE_PINS),'incomplete retained import buffers')
    require(not any(n in sys.modules for n in (*LOAD_ORDER,AUDITOR)),'local audit module already imported')
    for name in LOAD_ORDER:
        require(name not in sys.modules, 'local audit module appeared before checked-buffer dispatch')
        module=types.ModuleType(name);module.__file__=str(CLOUD/(name+'.py'));module.__package__=''
        sys.modules[name]=module
        exec(compile(buffers[name],module.__file__,'exec',dont_inherit=True,optimize=0),module.__dict__)
    require(AUDITOR not in sys.modules, 'auditor module appeared before checked-buffer dispatch')
    return sys.modules['hol_remaining100_snapshot_v2']

def reference(snapshot,ref,expected_path=None):
    require(type(ref)is dict and set(ref)=={'path','sha256'},'exact reference fields')
    path=ref['path'];digest=ref['sha256']
    require(type(path)is str and Path(path).is_absolute()and str(Path(path))==path and '..'not in Path(path).parts,'canonical reference path')
    require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'reference SHA256 required')
    require(expected_path is None or path==str(expected_path),'reference path differs')
    p=Path(path)
    for parent in reversed(p.parents):require(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve(strict=True)==parent,'reference ancestor alias')
    st=p.lstat();require(stat.S_ISREG(st.st_mode)and st.st_nlink==1 and p.resolve(strict=True)==p,'reference must be exclusive regular canonical file')
    return snapshot.json(path,digest)

def false_flags(value):
    require(value.get('proof_acceptance')is False and value.get('full_port_complete')is False,'scheduling evidence claims proof acceptance')

def leader(value):
    require(type(value)is dict and set(value)=={'pid','pgrp','ppid','start_ticks','rss_bytes','state'},'leader shape')
    for key in ('pid','pgrp','start_ticks'):integer(value[key],key,True)
    for key in ('ppid','rss_bytes'):integer(value[key],key)
    require(value['pid']==value['pgrp'] and type(value['state'])is str and len(value['state'])==1 and value['state']in'RSDZTWtXxKWPI','leader group/state')
    return value

def identity_key(row):
    leader(row);return(row['pid'],row['pgrp'],row['start_ticks'])

def parse_observation(row):
    require(type(row)is dict and set(row)in ({'pid','pgrp','start_ticks','state','raw_stat'},{'pid','ppid','pgrp','start_ticks','state','raw_stat'}),'absence row shape')
    integer(row['pid'],'observed PID',True);raw=row['raw_stat'];require(type(raw)is str and '\x00'not in raw,'raw process text')
    header,separator,tail=raw.rstrip('\n').rpartition(') ');prefix,opening,_=header.partition(' (')
    require(separator and opening and prefix==str(row['pid']),'raw process header')
    parts=tail.split();require(len(parts)>=50 and len(parts[0])==1 and parts[0]in'RSDZTWtXxKWPI','raw process fields')
    require(all(re.fullmatch('-?[0-9]+',v)is not None for v in parts[1:]),'raw numeric process fields')
    values={'pid':row['pid'],'ppid':int(parts[1]),'pgrp':int(parts[2]),'start_ticks':int(parts[19]),'state':parts[0],'raw_stat':raw}
    require(values['ppid']>=0 and values['pgrp']>=0 and values['start_ticks']>=0 and int(parts[3])>=0,'negative process identity')
    require(all(type(row[k])is type(values[k])and row[k]==values[k]for k in row),'raw/structured absence differs')
    return values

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

def exact(value, fields, label):
    require(type(value) is dict and set(value) == set(fields.split()), 'closed fields: '+label)

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def regular_reference(snapshot, ref, path=None):
    return reference(snapshot, ref, path)

def validate_absence(value, leaders, pids, earliest, latest, same_json):
    require(value['schema'] in ('hol_remaining100_recovered_root_absence_v1',
                              'hol_remaining100_completed_audit_root_absence_v3'), 'absence schema')
    false_flags(value)
    keys = [identity_key(row) for row in leaders]
    require(len(keys) == len(set(keys)) and len({row['pgrp'] for row in leaders}) == len(leaders),
            'ambiguous or repeated guarded group')
    require(sorted(identity_key(row) for row in value['leaders']) == sorted(keys), 'absence leader union')
    require(same_json(value['groups'], sorted(row['pgrp'] for row in leaders)), 'absence group list')
    for key in ('members', 'errors', 'disappeared'):
        require(same_json(value[key], []), 'incomplete absence '+key)
    rows = value['observations']
    require(type(rows) is list and bool(rows), 'empty absence observations')
    parsed = [parse_observation(row) for row in rows]
    require(len({row['pid'] for row in parsed}) == len(parsed), 'duplicate observation PID')
    require(all(row['pgrp'] not in value['groups'] and row['pid'] not in pids for row in parsed),
            'retained group or known launcher remains')
    require(earliest <= timestamp(value['started_utc']) <= timestamp(value['finished_utc']) <= latest,
            'absence chronology')

def validate_missing_collection(value, same_json):
    exact(value, 'schema recorded_utc original_session_id session_retrieval workspace_check '
          'resource_and_retained_status_check direct_tool_terminal_collected parent_exit_reobserved '
          'proof_acceptance full_port_complete', 'missing-session observation')
    require(value['schema'] == 'hol_remaining100_reconnect_tool_observations_v1', 'missing-session schema')
    require(type(value['original_session_id']) is int and value['original_session_id'] == 42729,
            'missing-session identity')
    require(same_json(value['session_retrieval'], {
        'tool':'write_stdin',
        'arguments':{'session_id':42729,'chars':'','yield_time_ms':1000,'max_output_tokens':2000},
        'result':{'status':'rejected','reason':'write_stdin failed: Unknown process id 42729'}}),
        'missing session is not a terminal collection')
    require(value['direct_tool_terminal_collected'] is False and value['parent_exit_reobserved'] is False,
            'invented direct collection or parent exit')
    false_flags(value)
    return missing_collection_timestamp(value['recorded_utc'])

def validate_peer(value, metadata_ref, snapshot, same_json):
    exact(value, 'schema reviewer recorded_utc source_review_passed blocking_findings checked_files '
          'root_metadata_observation direct_tool_terminal_collected parent_exit_reobserved admission_scope '
          'all106_receipts_metadata_verified known8_metadata_verified '
          'receipt_metadata_not_independent_command_reexecution proof_acceptance full_port_complete',
          'independent recovery review')
    require(value['schema'] == 'hol_remaining100_independent_recovery_review_v1', 'peer recovery schema')
    require(type(value['reviewer']) is str and value['reviewer'].strip() and value['reviewer'] != 'root',
            'separate recovery reviewer required')
    require(value['source_review_passed'] is True and same_json(value['blocking_findings'], []),
            'recovery metadata review did not pass')
    for key in ('all106_receipts_metadata_verified', 'known8_metadata_verified',
                'receipt_metadata_not_independent_command_reexecution'):
        require(value[key] is True, 'missing recovery review fact '+key)
    require(value['admission_scope'] == ADMISSION_SCOPE and
            value['direct_tool_terminal_collected'] is False and value['parent_exit_reobserved'] is False,
            'recovery peer claims ordinary collection or broader authority')
    require(same_json(value['root_metadata_observation'], metadata_ref), 'peer metadata anchor')
    require(type(value['checked_files']) is dict and
            value['checked_files'].get(metadata_ref['path']) == metadata_ref['sha256'], 'peer lacks metadata pin')
    for path, digest in value['checked_files'].items():
        snapshot.file(path, digest)
    false_flags(value)
    return timestamp(value['recorded_utc'])

def verify_receipt(snapshot, ref, began, ended, same_json, required_zero=False):
    receipt = reference(snapshot, ref)
    require(type(receipt['schema']) is int and receipt['schema'] == 1 and
            receipt['runner_sha256'] == RUNNER_SHA and receipt['scope'] == 'command execution evidence only',
            'guarded receipt origin')
    code = integer(receipt['exit_code'], 'receipt exit')
    require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped') and
            ((code == 0) == (receipt['status'] == 'command_passed_not_proof_accepted')), 'receipt terminal consistency')
    require(not required_zero or (code == 0 and receipt['failure'] is None), 'producer command did not pass')
    require(began <= timestamp(receipt['started_utc']) <= timestamp(receipt['finished_utc']) <= ended,
            'receipt interval')
    false_flags(receipt)
    leader(receipt['leader'])
    return receipt

def verify_later_jobs(snapshot, jobs, last, leaders, pids, same_json, strict_json_loads):
    require(type(jobs) is list, 'later jobs must be a list')
    sessions, receipts_seen = set(), set()
    for job in jobs:
        exact(job, 'session_id collection outcome launch_start receipt_refs all_command_receipts_listed '
              'unrecorded_child_group_identity', 'later completed job')
        session = integer(job['session_id'], 'later session', True)
        require(session != 42729 and session not in sessions, 'duplicate or producer later job')
        sessions.add(session)
        require(job['all_command_receipts_listed'] is True and job['unrecorded_child_group_identity'] is False,
                'later job has incomplete or unknown child evidence')
        collection = reference(snapshot, job['collection'])
        outcome = reference(snapshot, job['outcome'])
        start = reference(snapshot, job['launch_start'])
        require(collection['tool'] == 'write_stdin' and type(collection['session_id']) is int and
                collection['session_id'] == session and type(collection['arguments']['session_id']) is int and
                collection['arguments']['session_id'] == session, 'later terminal must be explicitly collected')
        result = collection['tool_result']
        code = integer(result['exit_code'], 'later collected exit')
        require(code in (0,1) and type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == code,
                'later terminal exit differs')
        require(type(result['chunk_id']) is str and result['chunk_id'] and
                type(result['wall_time_seconds']) in (int,float) and 0 <= result['wall_time_seconds'] < float('inf'),
                'later collection metadata')
        require(same_json(strict_json_loads(result['output']), outcome), 'later collected output differs')
        for record in (collection, outcome, start): false_flags(record)
        began, ended, collected = map(timestamp, (outcome['started_utc'], outcome['finished_utc'], collection['recorded_utc']))
        require(last <= began <= ended <= collected, 'later job chronology')
        last = collected
        pids.append(integer(start['launcher_pid'], 'later launcher', True))
        refs = job['receipt_refs']
        require(type(refs) is list and bool(refs), 'later zero-command or unsupported job requires a successor')
        for ref in refs:
            receipt = verify_receipt(snapshot, ref, began, ended, same_json)
            require(ref['path'] not in receipts_seen, 'repeated later receipt')
            receipts_seen.add(ref['path']); leaders.append(receipt['leader'])
    return last

def validate_recovery(snapshot, certificate, plan, same_json, strict_json_loads):
    exact(certificate, 'schema issuer session_id recorded_utc original_session_start missing_session_collection '
          'persisted_outer_outcome source_launcher producer_plan producer_result producer_ledger receipt_refs '
          'known_lower_bound root_metadata_observation independent_recovery_review fresh_absence '
          'direct_tool_terminal_collected parent_exit_reobserved all_recorded_commands_terminal '
          'receipt_exit_codes_all_zero admission_scope all_later_jobs_listed later_jobs '
          'all_known_launcher_pids proof_acceptance full_port_complete', 'root recovered session')
    require(certificate['schema'] == 'hol_remaining100_root_recovered_session_v1' and
            certificate['issuer'] == 'root' and type(certificate['session_id']) is int and
            certificate['session_id'] == 42729, 'exact recovered session authority')
    require(certificate['admission_scope'] == ADMISSION_SCOPE and
            certificate['direct_tool_terminal_collected'] is False and certificate['parent_exit_reobserved'] is False,
            'recovery cannot manufacture terminal collection or parent exit')
    for key in ('all_recorded_commands_terminal','receipt_exit_codes_all_zero','all_later_jobs_listed'):
        require(certificate[key] is True, 'incomplete root recovery assertion '+key)
    false_flags(certificate)
    require(same_json(certificate['source_launcher'], {'path':str(PRODUCER_LAUNCHER),'sha256':PRODUCER_LAUNCHER_SHA}) and
            same_json(certificate['producer_plan'], {'path':str(PRODUCER_PLAN),'sha256':PLAN_SHA}) and
            same_json(certificate['known_lower_bound'], {'path':str(LOWER),'sha256':LOWER_SHA}), 'recovered source origin')
    snapshot.file(PRODUCER_LAUNCHER, PRODUCER_LAUNCHER_SHA)
    start = reference(snapshot, certificate['original_session_start'], ORIGINAL_SESSION_START)
    require(start['schema'] == 'hol_remaining100_actual_outer_session_start_v6' and
            start['tool'] == 'exec_command' and type(start['tool_result']['session_id']) is int and
            start['tool_result']['session_id'] == 42729 and 'exit_code' not in start['tool_result'],
            'original session-start identity')
    false_flags(start)
    missing = reference(snapshot, certificate['missing_session_collection'], MISSING_COLLECTION)
    missing_time = validate_missing_collection(missing, same_json)
    outcome = reference(snapshot, certificate['persisted_outer_outcome'], PERSISTED_OUTCOME)
    require(outcome['schema'] == 'hol_remaining100_actual_outer_outcome_v6' and
            type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == 0 and
            type(outcome['producer_exit_code']) is int and outcome['producer_exit_code'] == 0 and
            outcome['status'] == 'producer_exited_zero_not_proof_accepted' and
            outcome['producer_plan_sha256'] == PLAN_SHA, 'retained producer outcome differs')
    require(same_json(outcome['command_argv'], plan['launch_argv']) and
            outcome['root_gate_path'] == str(BASE_GATE) and outcome['root_gate_sha256'] == BASE_GATE_SHA,
            'retained launch recipe or activation differs')
    false_flags(outcome)
    began, ended = timestamp(outcome['started_utc']), timestamp(outcome['finished_utc'])
    require(began <= ended <= missing_time, 'recovery predates retained outcome')
    result = reference(snapshot, certificate['producer_result'], BUILD/'remaining100-result.json')
    ledger = reference(snapshot, certificate['producer_ledger'], BUILD/'remaining100-ledger.json')
    require(result['status'] == 'fresh_remaining100_exact516_exports_and_state_extension_passed' and
            'exception' not in result and result['plan_sha256'] == PLAN_SHA and
            result['port_proof_acceptance'] is False and result['full_port_complete'] is False,
            'retained producer result differs')
    require(result['ledger_sha256'] == certificate['producer_ledger']['sha256'], 'ledger anchor mismatch')
    refs, commands = certificate['receipt_refs'], result['commands']
    require(type(refs) is list and type(commands) is list and len(refs) == len(commands) == len(plan['recipe']) == 106,
            'exact complete106 producer chain required')
    require(len({r['path'] for r in refs}) == 106, 'duplicate producer receipt')
    derived = [{'path':str(Path(row['attempt'])/'receipt.json'),'sha256':row['receipt_sha256']} for row in commands]
    require(same_json(refs, derived), 'ordered receipts differ from retained result')
    base = snapshot.json(BASE_GATE, BASE_GATE_SHA)
    old = reference(snapshot, base['fresh_root_absence'])
    leaders = list(old['leaders']); require(len(leaders) == 124, 'inherited124 group boundary')
    require(timestamp(base['issued_utc']) <= began, 'producer predates original gate')
    loaded = []
    for ref, entry, expected in zip(refs, commands, plan['recipe']):
        require(entry['label'] == expected['label'] and same_json(entry['command'], expected['command']) and
                Path(entry['attempt']).parent == EVIDENCE, 'producer command order or evidence root')
        receipt = verify_receipt(snapshot, ref, began, ended, same_json, required_zero=True)
        require(same_json(receipt['command'], expected['command']), 'actual receipt command differs from plan')
        leaders.append(receipt['leader']); loaded.append(receipt)
    lower = snapshot.json(LOWER, LOWER_SHA)
    require(lower['schema'] == 'hol_remaining100_root_recorded_command_lower_bound_v1' and
            lower['session_id'] == 42729 and lower['actual_recorded_commands_at_least'] == 8 and
            len(lower['command_receipts']) == 8 and
            lower['partial_observation_not_terminal_collection_or_complete_receipt_list'] is True and
            lower['precommand_zero_receipt_description_incompatible_with_observed_history'] is True,
            'known-eight lower-bound origin')
    pairs = {(ref['path'],ref['sha256']):row for ref,row in zip(refs,loaded)}
    for known in lower['command_receipts']:
        key = (known['path'],known['sha256']); require(key in pairs, 'known receipt omitted or replaced')
        require(all(same_json(known[name],pairs[key][name]) for name in ('command','leader','started_utc','finished_utc')),
                'known receipt metadata changed')
    metadata = reference(snapshot, certificate['root_metadata_observation'])
    exact(metadata, 'schema issuer recorded_utc scope input_refs input_observations ordered_command_receipts '
          'producer_result producer_ledger outer_outcome expected_command_count actual_command_count '
          'known_lower_bound all106_receipts_complete known8_exact_subset receipt_file_membership_complete '
          'all_inputs_reread_unchanged direct_tool_terminal_collected parent_exit_reobserved proof_acceptance '
          'full_port_complete', 'root metadata observation')
    require(metadata['schema'] == 'hol_remaining100_root_metadata_observation_v1' and metadata['issuer'] == 'root' and
            metadata['scope'] == 'retained_metadata_after_lost_tool_session_only' and
            metadata['direct_tool_terminal_collected'] is False and metadata['parent_exit_reobserved'] is False,
            'metadata observation scope')
    for key in ('all106_receipts_complete','known8_exact_subset','receipt_file_membership_complete','all_inputs_reread_unchanged'):
        require(metadata[key] is True, 'missing complete metadata fact '+key)
    for key in ('expected_command_count','actual_command_count'):
        require(type(metadata[key]) is int and metadata[key] == 106, 'metadata count')
    false_flags(metadata)
    require(type(metadata['input_refs']) is dict and bool(metadata['input_refs']), 'metadata source and input pins')
    for path, digest in metadata['input_refs'].items(): snapshot.file(path, digest)
    observed = metadata['ordered_command_receipts']
    require(type(observed) is list and len(observed) == 106, 'metadata ordered106')
    for ref, entry, receipt, row in zip(refs, commands, loaded, observed):
        require(row['path'] == ref['path'] and row['sha256'] == ref['sha256'] and row['label'] == entry['label'] and
                all(same_json(row[k],receipt[k]) for k in ('command','leader','started_utc','finished_utc','status','exit_code')),
                'metadata receipt row differs')
    for name in ('producer_result','producer_ledger','known_lower_bound'):
        require(same_json(metadata[name], certificate[name]), 'metadata descriptor differs: '+name)
    require(same_json(metadata['outer_outcome'], certificate['persisted_outer_outcome']), 'metadata outcome descriptor differs')
    for ref in [*refs, certificate['producer_result'], certificate['producer_ledger'], certificate['persisted_outer_outcome'],
                certificate['source_launcher'], certificate['producer_plan'], certificate['known_lower_bound'],
                certificate['original_session_start'], certificate['missing_session_collection']]:
        require(metadata['input_refs'].get(ref['path']) == ref['sha256'], 'metadata did not bind selected input')
    peer = reference(snapshot, certificate['independent_recovery_review'])
    peer_time = validate_peer(peer, certificate['root_metadata_observation'], snapshot, same_json)
    for path, digest in metadata['input_refs'].items():
        require(peer['checked_files'].get(path) == digest, 'peer omitted a metadata input')
    require(missing_time <= timestamp(metadata['recorded_utc']) <= peer_time <= timestamp(certificate['recorded_utc']),
            'metadata/review/certificate chronology')
    pids = certificate['all_known_launcher_pids']
    require(type(pids) is list and bool(pids) and all(type(p) is int and p > 0 for p in pids) and
            len(pids) == len(set(pids)) and 230419 in pids, 'complete unique known launcher PID assertion')
    require(all(job['launcher_pid'] in pids for job in base['intervening_jobs']), 'preserved immediate launcher omitted')
    pids = list(pids)
    last = verify_later_jobs(snapshot, certificate['later_jobs'], ended, leaders, pids, same_json, strict_json_loads)
    require(set(pids) <= set(certificate['all_known_launcher_pids']), 'later launcher omitted from all-known list')
    absence = reference(snapshot, certificate['fresh_absence'])
    validate_absence(absence, leaders, pids, max(last,peer_time), timestamp(certificate['recorded_utc']), same_json)
    return {'leaders':leaders,'required_absent_pids':pids,'certificate_utc':certificate['recorded_utc'],
            'producer_result':certificate['producer_result'],'producer_ledger':certificate['producer_ledger'],
            'producer_receipt_count':106,'later_job_count':len(certificate['later_jobs']),
            'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,'admission_scope':ADMISSION_SCOPE}

def validate_activation(snapshot, activation, same_json, strict_json_loads, now):
    exact(activation, 'schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed issued_utc recipe guard '
          'root_source_review recovery_certificate baseline_activation producer_plan fresh_absence resource_policy '
          'report proof_acceptance full_port_complete', 'audit activation')
    require(activation['schema'] == 'hol_remaining100_completed_audit_root_activation_v3' and activation['issuer'] == 'root',
            'root audit activation required')
    for key in ('one_shot','serial_slot_assigned','all_jobs_since_recovery_listed'):
        require(activation[key] is True, 'root must assign one-shot complete slot')
    false_flags(activation)
    issued = timestamp(activation['issued_utc'])
    require(0 <= (now-issued).total_seconds() <= 120, 'stale or future audit activation')
    require(same_json(activation['resource_policy'], POLICY) and activation['report'] == str(REPORT), 'policy/report differs')
    recipe = reference(snapshot, activation['recipe'], RECIPE)
    require(recipe['schema'] == 'hol_remaining100_completed_audit_launch_recipe_v3' and
            recipe['execution_authorization'] is False and recipe['launchable'] is False and
            same_json(recipe['resource_policy'], POLICY) and recipe['report'] == str(REPORT), 'inert recipe differs')
    require(same_json(activation['guard'], recipe['guard']) and activation['guard']['path'] == str(Path(__file__).absolute()),
            'guard binding differs')
    snapshot.file(activation['guard']['path'], activation['guard']['sha256'])
    review = reference(snapshot, activation['root_source_review'])
    require(review['schema'] == 'hol_remaining100_completed_audit_root_source_review_v3' and
            review['source_review_passed'] is True and same_json(review['blocking_findings'], []) and
            review['execution_authorization'] is False, 'separate root source review required')
    false_flags(review)
    for ref in (activation['recipe'], activation['guard']):
        require(review['checked_files'].get(ref['path']) == ref['sha256'], 'source review lacks guard or recipe pin')
    for name, digest in PURE_PINS.items():
        require(review['checked_files'].get(str(CLOUD/(name+'.py'))) == digest, 'source review lacks local helper')
    for path, digest in review['checked_files'].items(): snapshot.file(path, digest)
    require(same_json(activation['baseline_activation'], {'path':str(BASE_GATE),'sha256':BASE_GATE_SHA}) and
            same_json(activation['producer_plan'], {'path':str(PRODUCER_PLAN),'sha256':PLAN_SHA}), 'wrong producer origin')
    plan = reference(snapshot, activation['producer_plan'])
    recovery = reference(snapshot, activation['recovery_certificate'], RECOVERY_CERTIFICATE)
    context = validate_recovery(snapshot, recovery, plan, same_json, strict_json_loads)
    absence = reference(snapshot, activation['fresh_absence'])
    validate_absence(absence, context['leaders'], context['required_absent_pids'],
                     timestamp(context['certificate_utc']), issued, same_json)
    return context

def write_record(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--activation', required=True); parser.add_argument('--activation-sha256', required=True)
    args = parser.parse_args()
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and
            sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized Python -I -B required')
    require(Path(sys.executable).resolve(strict=True) == PYTHON, 'selected interpreter differs')
    regular_bytes(PYTHON, PYTHON_SHA)
    for name,value in os.environ.items():
        require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE',
                'COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or
                name.startswith(('LD_','DYLD_'))), 'active runtime override '+name)
    buffers = {name:regular_bytes(CLOUD/(name+'.py'),digest) for name,digest in PURE_PINS.items()}
    pure = load_pure_buffers(buffers)
    require(not os.path.lexists(OUT) and OUT.parent.resolve(strict=True) == OUT.parent, 'fresh audit directory required')
    OUT.mkdir()
    try:
        snapshot = pure.Snapshot()
        require(type(args.activation) is str and str(Path(args.activation)) == args.activation and
                Path(args.activation).is_relative_to(CLOUD/'evidence') and Path(args.activation) != CLOUD/'evidence',
                'canonical repository-evidence activation required')
        activation = reference(snapshot, {'path':args.activation,'sha256':args.activation_sha256})
        context = validate_activation(snapshot, activation, pure.same_json, pure.strict_json_loads,
                                      datetime.datetime.now(datetime.timezone.utc))
        for name,digest in PURE_PINS.items(): snapshot.file(CLOUD/(name+'.py'),digest)
        observations = snapshot.finish()
        # Resource and process admission are observed after all input checks.
        memory = sys.modules['linux_job'].memory_sample()
        require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes'] >= 9*1024**3,
                'measured headroom below 2GiB cap plus 7GiB reserve')
        disk = shutil.disk_usage(ROOT).free
        require(type(disk) is int and disk >= 4*1024**3, 'actual free disk below4GiB')
        groups = scan_groups(context['leaders'])
        require(all(row['pid'] not in context['required_absent_pids'] for row in groups['observations']),
                'known prior launcher remains in final scan')
        write_record(ADMISSION, {'schema':'hol_remaining100_completed_audit_admission_v3','recorded_utc':utc(),
            'activation':{'path':args.activation,'sha256':args.activation_sha256},'recovery':context,
            'input_pins':snapshot.files,'terminal_input_observations':observations,'memory':memory,
            'disk_free_bytes':disk,'final_prior_group_scan':groups,'resource_policy':POLICY,
            'proof_acceptance':False,'full_port_complete':False})
        sys.argv = [str(CLOUD/(AUDITOR+'.py')),'--build-dir',str(BUILD),'--evidence',str(EVIDENCE),'--report',str(REPORT)]
        exec(compile(buffers[AUDITOR],str(CLOUD/(AUDITOR+'.py')),'exec',dont_inherit=True,optimize=0),
             {'__name__':'__main__','__file__':str(CLOUD/(AUDITOR+'.py'))})
        # No filesystem callback, input reread or import after auditor.main.
    except BaseException as error:
        write_record(OUT/'guard-failure.json', {'schema':'hol_remaining100_completed_audit_guard_failure_v3',
            'recorded_utc':utc(),'exception':type(error).__name__+': '+str(error),
            'prior_group_scan':error.report if isinstance(error,GroupScanRefusal) else None,
            'proof_acceptance':False,'full_port_complete':False})
        raise

if __name__=='__main__':main()
