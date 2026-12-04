"""Conditional root launch of frozen HOL100 recipe, launcher V6; no execution on import."""
import os
import sys


def optimization_guard(flags=None, environment=None):
    flags = sys.flags if flags is None else flags
    environment = os.environ if environment is None else environment
    if flags.optimize != 0 or environment.get('PYTHONOPTIMIZE'):
        raise RuntimeError('Python optimization is forbidden for launcher and proof driver')


optimization_guard()

import argparse
import stat
import datetime
import json
import re
from pathlib import Path
import shutil
import subprocess
import traceback

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
from hol_remaining100_snapshot_v2 import Snapshot, strict_json_loads, same_json
import hol_remaining100_contract_v1 as contract
import linux_job

PLAN = CLOUD / 'remaining100-outer-launch-candidate-v6.json'
PLAN_SHA = 'e2c56629b3509dfe79ed9bd4a89fedfac4af8da3174e80ee9551bc6b57df87b2'
OUT = CLOUD / 'evidence/hol-remaining100-actual-launch-v6'
BUILD = Path('/workspace/.proof-native/hol-linux-remaining100-v3')
EVIDENCE = Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v3')
LOG = Path('/workspace/.proof-native/cloud-bootstrap/hol-remaining100-v3.log')

RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'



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


def failed_prefix(snapshot, gate):
    for path,digest in gate['failure_control_sha256'].items(): snapshot.file(path,digest)
    collection = snapshot.json(gate['collection_path'],gate['failure_control_sha256'][gate['collection_path']])
    outcome = snapshot.json(gate['outcome_path'],gate['failure_control_sha256'][gate['outcome_path']])
    require(collection['schema']=='failed_main_prefix1713_preparation_actual_outer_session_collection_v1','wrong prefix collection schema')
    integer(collection['session_id'],'prefix session',expected=21440)
    returned = collection['tool_result']; integer(returned['exit_code'],'prefix collected exit',expected=1)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing prefix terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid prefix collection duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'prefix collection/outcome differs')
    require(outcome['schema']=='failed_main_prefix1713_preparation_actual_outer_outcome_v1' and same_json(outcome['command_argv'],gate['outer_argv']) and outcome['outer_log']==gate['outer_log'],'wrong prefix outer identity')
    integer(outcome['outer_exit_code'],'prefix outer exit',expected=1)
    require(outcome['actual_proof_execution'] is False,'prefix outcome claims proof execution')
    receipt = snapshot.json(gate['receipt_path'],gate['failure_control_sha256'][gate['receipt_path']])
    initial = snapshot.json(gate['request_path'],receipt['evidence_files']['request.json'])
    for record in (receipt,initial): integer(record['schema'],'prefix runner schema',expected=1)
    integer(receipt['exit_code'],'prefix runner exit',expected=1)
    require(receipt['status']=='command_failed' and receipt['failure']=='RuntimeError: nonzero command exit','wrong prefix failure')
    require(not any(key in receipt for key in ('outputs','stop_action','emergency_stop')),'prefix resource/output stop differs')
    require(initial['status']=='not_started' and initial['failure'] is None and initial['exit_code'] is None,'wrong prefix initial request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(initial[key],receipt[key]),'prefix request/receipt differs: '+key)
    require(same_json(receipt['command'],gate['worker_argv']) and receipt['cwd']==str(ROOT) and receipt['runner_sha256']==RUNNER_SHA,'wrong prefix runner identity')
    require(same_json(receipt['policy'],gate['policy']),'wrong prefix policy')
    require(same_json(receipt['inputs'],gate['historical_input_sha256']) and same_json(receipt['expected_outputs'],gate['historical_expected_outputs']),'wrong prefix historical IO descriptors')
    require(same_json(receipt['evidence_files'],gate['raw_evidence_sha256']),'wrong prefix raw evidence set')
    diagnosis = snapshot.json(gate['diagnosis_path'],gate['failure_control_sha256'][gate['diagnosis_path']])
    require(diagnosis['schema']=='failed_main_prefix1713_preparation_root_failure_observation_v1' and diagnosis['failure']=='RuntimeError: unlisted archive member: preservation/inventory-before.json','wrong prefix diagnosis')
    integer(diagnosis['outer_session_id'],'prefix diagnosis session',expected=21440)
    integer(diagnosis['collected_outer_exit'],'prefix diagnosis exit',expected=1)
    require(diagnosis['receipt_status']=='command_failed','prefix diagnosis status differs')
    for key in ('actual_kernel_certificate','actual_proof_tools_run','build_directory_created','original_archive_modified','usable_as_origin'):
        require(diagnosis[key] is False,'prefix diagnosis claims completed preparation: '+key)
    require(same_json(diagnosis['outer_collection'],{'path':gate['collection_path'],'sha256':gate['failure_control_sha256'][gate['collection_path']]}),'prefix diagnosis collection differs')
    require(same_json(diagnosis['group_absence'],{'path':gate['absence_path'],'sha256':gate['failure_control_sha256'][gate['absence_path']]}),'prefix diagnosis absence differs')
    for path,row in diagnosis['diagnostic_snapshots'].items():
        require(gate['failure_control_sha256'].get(path)==row['sha256'],'prefix snapshot pin differs')
    absence = snapshot.json(gate['absence_path'],gate['failure_control_sha256'][gate['absence_path']])
    require(absence['schema']=='failed_main_prefix1713_preparation_post_terminal_group_absence_v1','wrong prefix absence schema')
    require(same_json(absence['receipt'],{'path':gate['receipt_path'],'sha256':gate['failure_control_sha256'][gate['receipt_path']]}) and same_json(absence['leader'],receipt['leader']),'prefix absence leader differs')
    validate_absence(absence,[receipt['leader']],gate['observation_count'])
    times=[timestamp(receipt['started_utc']),timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),prefix_timestamp(collection['recorded_utc']),timestamp(absence['started_utc']),timestamp(absence['finished_utc'])]
    require(times==sorted(times) and timestamp(outcome['started_utc'])<=times[0],'prefix terminal chronology differs')
    for record in (collection,outcome,receipt,initial,diagnosis,absence):
        require(record['proof_acceptance'] is False and record['full_port_complete'] is False,'prefix scheduling record claims acceptance')
    return collection,outcome,receipt


def failed_native(snapshot, gate):
    """Pinned failure scheduling only; does not import another launcher."""
    for path, digest in gate['failure_control_sha256'].items():snapshot.file(path, digest)
    collection = snapshot.json(gate['collection_path'],gate['actual_terminal_collection_sha256'])
    outcome = snapshot.json(gate['outcome_path'],gate['actual_terminal_outcome_sha256'])
    require(collection['schema']==gate['collection_schema'],'wrong native collection schema')
    integer(collection['session_id'],'native outer session',expected=2970)
    returned=collection['tool_result']
    integer(returned['exit_code'],'native collected exit',expected=1)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing native terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid native terminal duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'native collected output differs')
    require(outcome['schema']==gate['outcome_schema'] and outcome['command_argv']==gate['argv'] and outcome['outer_log']==gate['outer_log'],'native outcome identity differs')
    integer(outcome['outer_exit_code'],'native outer exit',expected=1)
    receipt=snapshot.json(gate['receipt_path'],gate['actual_terminal_receipt_sha256'])
    integer(receipt['schema'],'native runner schema',expected=1)
    integer(receipt['exit_code'],'native runner exit',expected=1)
    require(receipt['status']=='command_failed' and receipt['failure']=='RuntimeError: nonzero command exit','wrong native failure')
    require('outputs' not in receipt and 'stop_action' not in receipt and 'emergency_stop' not in receipt,'native failure is not expected worker refusal')
    require(receipt['command']==gate['worker_argv'] and receipt['cwd']==str(ROOT) and receipt['runner_sha256']==RUNNER_SHA,'native runner identity differs')
    request=snapshot.json(Path(gate['receipt_path']).with_name('request.json'),receipt['evidence_files']['request.json'])
    integer(request['schema'],'native request schema',expected=1)
    require(request['status']=='not_started' and request['exit_code'] is None and request['failure'] is None,'wrong native initial request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(request[key],receipt[key]),'native request/receipt mismatch: '+key)
    phase=snapshot.json(gate['phase_path'],gate['failure_control_sha256'][gate['phase_path']])
    integer(phase['schema'],'native phase schema',expected=1)
    require(phase['phase']=='conagua' and phase['status']=='failed' and phase['error']=='RuntimeError: Compiler reported an admitted declaration','wrong native phase failure')
    require(len(phase['commands'])==2,'wrong native command count')
    for row,name in zip(phase['commands'],('build.log','freshness.log')):
        integer(row['exit_code'],'native build/freshness exit',expected=0)
        require(row['log']==name and row['log_sha256']==gate['failure_control_sha256'][str(Path(gate['phase_path']).parent/name)],'wrong native command log binding')
    diagnosis=snapshot.json(gate['failure_diagnosis_path'],gate['failure_control_sha256'][gate['failure_diagnosis_path']])
    require(diagnosis['schema']=='native_conagua_default_failure_root_observation_v1' and diagnosis['status']=='failed_on_upstream_admitted_declarations','wrong native root diagnosis')
    integer(diagnosis['outer_exit_code'],'native diagnosis exit',expected=1)
    integer(diagnosis['outer_session_id'],'native diagnosis session',expected=2970)
    require(diagnosis['phase_error']==phase['error'] and same_json(diagnosis['build_and_no_build_freshness_exit_codes'],[0,0]),'native diagnosis mismatch')
    require(diagnosis['receipt_path']==gate['receipt_path'] and diagnosis['receipt']['sha256']==gate['actual_terminal_receipt_sha256'],'native diagnosis receipt mismatch')
    require(same_json(diagnosis['admitted_declarations'],[{'name':'ConLeche.model_exists','source_line':123},{'name':'ConLeche.no_False_declaration','source_line':132}]),'wrong native admissions')
    require(diagnosis['build_integrity_accepted'] is False and diagnosis['successful_native_audit_run'] is False,'native failure is not accepted')
    absence=snapshot.json(gate['recorded_absence_path'],gate['failure_control_sha256'][gate['recorded_absence_path']])
    require(absence['schema']=='native_conagua_post_terminal_group_absence_v1','wrong native absence schema')
    require(same_json(absence['receipt'],{'path':gate['receipt_path'],'sha256':gate['actual_terminal_receipt_sha256']}) and same_json(absence['leader'],receipt['leader']),'native absence identity mismatch')
    leader=receipt['leader']
    for key in ('pid','pgrp','start_ticks'):integer(leader[key],'native leader '+key,positive=True)
    require(leader['pid']==leader['pgrp'],'native group leader differs')
    validate_absence(absence,[leader],165)
    times=[phase['finished_utc'],receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']]
    times=[timestamp(value) for value in times]
    require(times==sorted(times),'native terminal/absence chronology differs')
    for row in (collection,outcome,receipt,request,phase,diagnosis,absence):
        require(row['proof_acceptance'] is False and row['full_port_complete'] is False,'native scheduling record claims acceptance')
    snapshot.file(gate['outer_log'])
    return collection,outcome,receipt


def failed_promotion(snapshot, gate):
    """Only the exact preserved failed694 scheduling boundary; never a kernel."""
    for path,digest in gate['failure_control_sha256'].items():snapshot.file(path,digest)
    collection=snapshot.json(gate['collection_path'],gate['actual_terminal_collection_sha256'])
    outcome=snapshot.json(gate['outcome_path'],gate['actual_terminal_outcome_sha256'])
    require(collection['schema']==gate['collection_schema'],'wrong694collection schema')
    integer(collection['session_id'],'694collected session',expected=58410)
    returned=collection['tool_result']
    integer(returned['exit_code'],'694collected exit',expected=1)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing694terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid694terminal duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'694collected output differs')
    require(outcome['schema']==gate['outcome_schema'] and outcome['command_argv']==gate['argv'] and outcome['outer_log']==gate['outer_log'],'694outcome identity differs')
    integer(outcome['outer_exit_code'],'694outer exit',expected=1)
    request=snapshot.json(gate['request_path'],gate['expected_request_sha256'])
    require(same_json(request,gate['expected_request']) and outcome['expected_request_sha256']==gate['expected_request_sha256'],'694planned request differs')
    result=snapshot.json(gate['result_path'],gate['actual_failed_result_sha256'])
    require(result['schema']=='rocq_partial_extension_result_v3' and result['status']=='not_passed' and result['driver_sha256']==gate['driver_sha256'],'694result is not exact failed driver')
    require(same_json(result['resource_contract'],request['resource_contract']) and result['partial_certificate_sha256']==request['partial_result_sha256'],'694result request linkage differs')
    require(type(result['exception']) is str and result['exception'],'694failure exception missing')
    require('kernel_receipt' not in result and 'recursive_kernel_checked' not in result and 'assumption_categories' not in result,'failed694must not claim kernel success')
    require(len(result['commands'])==37 and all(row['label']!='recursive_kernel' for row in result['commands']),'unexpected694command history/kernel')
    last=result['commands'][-1]
    require(same_json(last,gate['failed_command_reference']),'694failed last command differs')
    path=Path(last['receipt'])
    require(path.name=='receipt.json' and path.parent.parent==Path(gate['build'])/'evidence','694failed receipt outside generation')
    receipt=snapshot.json(path,last['receipt_sha256'])
    integer(receipt['schema'],'694runner schema',expected=1)
    integer(receipt['exit_code'],'694runner exit',expected=1)
    require(receipt['status']=='command_failed' and receipt['failure']=='RuntimeError: nonzero command exit','694not expected compile failure')
    require('outputs' not in receipt and 'stop_action' not in receipt and 'emergency_stop' not in receipt,'694failure is not ordinary nonzero compiler exit')
    require(receipt['command']==gate['failed_compile_argv'] and receipt['cwd']==gate['build'] and receipt['runner_sha256']==RUNNER_SHA,'694failed compiler identity differs')
    require(same_json(receipt['policy'],gate['failed_compile_policy']),'694failed compiler policy differs')
    require(receipt['inputs'].get(gate['request_path'])==gate['expected_request_sha256'],'694compiler did not bind planned request')
    require(receipt['inputs'].get(gate['failed_source']['staged_path'])==gate['failed_source']['historical_sha256'],'694failed staged source pin differs')
    require(receipt['expected_outputs']==[str(Path(gate['build'])/'AguaLArenaNameLiveSliceFrame.vo')],'694wrong attempted output')
    initial=snapshot.json(path.with_name('request.json'),receipt['evidence_files']['request.json'])
    integer(initial['schema'],'694initial schema',expected=1)
    require(initial['status']=='not_started' and initial['exit_code'] is None and initial['failure'] is None,'694wrong initial compiler request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(initial[key],receipt[key]),'694request/receipt mismatch: '+key)
    snapshot.file(path.with_name('command.log'),receipt['evidence_files']['command.log'])
    diagnosis=snapshot.json(gate['failure_diagnosis_path'],gate['failure_control_sha256'][gate['failure_diagnosis_path']])
    require(diagnosis['schema']=='persistent_string_promotion_failed_generation_preservation_v1','wrong694preservation schema')
    require(diagnosis['status']=='failed_generation_bytes_metadata_and_complete_archive_readback_preserved_before_repair','694failure not preserved')
    integer(diagnosis['outer_exit_code'],'694diagnosis exit',expected=1)
    integer(diagnosis['outer_session'],'694diagnosis session',expected=58410)
    for key,value in (('successful_markers',611),('original_partial_reuse',577),('fresh_compiles',34)):
        integer(diagnosis[key],'694preserved '+key,expected=value)
    require(diagnosis['kernel_executed'] is False and diagnosis['usable_as_origin'] is False and diagnosis['whole_generation_preserved'] is True and diagnosis['originals_unchanged'] is True,'694preservation scope differs')
    require(diagnosis['source_before_sha256']==gate['failed_source']['historical_sha256'] and diagnosis['pins'][gate['failed_source']['historical_repository_label']]==gate['failed_source']['historical_sha256'],'694historical source preservation differs')
    for name in ('request_path','result_path','collection_path','outcome_path','recorded_absence_path'):
        require(diagnosis['pins'][gate[name]]==gate['failure_control_sha256'][gate[name]],'694diagnosis terminal pin differs: '+name)
    require(diagnosis['pins'][str(path)]==last['receipt_sha256'],'694diagnosis failed receipt differs')
    absence=snapshot.json(gate['recorded_absence_path'],gate['failure_control_sha256'][gate['recorded_absence_path']])
    require(absence['schema']==gate['recorded_absence_schema'],'wrong694absence schema')
    require(same_json(absence['result'],{'path':gate['result_path'],'sha256':gate['actual_failed_result_sha256']}),'694absence result identity differs')
    require(len(absence['leaders'])==37,'694all37receipt leaders required')
    leaders=[]
    for index,(row,command) in enumerate(zip(absence['leaders'],result['commands'])):
        require(row['receipt']==command['receipt'] and row['receipt_sha256']==command['receipt_sha256'],'694absence command/receipt chain differs')
        prior=snapshot.json(row['receipt'],row['receipt_sha256'])
        require(same_json(prior['leader'],row['leader']),'694absence leader does not match actual receipt')
        integer(prior['schema'],'694prior runner schema',expected=1)
        integer(prior['exit_code'],'694prior exit',expected=0 if index<36 else 1)
        require(prior['status']==('command_passed_not_proof_accepted' if index<36 else 'command_failed'),'694prior terminal status differs')
        require(prior['proof_acceptance'] is False and prior['full_port_complete'] is False,'694prior receipt claims acceptance')
        leader=prior['leader']
        for key in ('pid','pgrp','start_ticks'):integer(leader[key],'694leader '+key,positive=True)
        require(leader['pid']==leader['pgrp'],'694group leader differs')
        leaders.append(leader)
    validate_absence(absence,leaders,gate['recorded_absence_observation_count'])
    times=[receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']]
    times=[timestamp(value) for value in times]
    require(times==sorted(times),'694terminal/absence chronology differs')
    for row in (collection,outcome,result,receipt,initial,absence,diagnosis):
        require(row['proof_acceptance'] is False and row['full_port_complete'] is False,'694scheduling record claims acceptance')
    snapshot.file(gate['outer_log'])
    return collection,outcome,receipt,leaders


def legacy_predecessors(snapshot, plan):
    native = plan['predecessors']['native']; promotion = plan['predecessors']['promotion694']
    prefix = plan['predecessors']['prefix1713']
    nc,no,nr = failed_native(snapshot,native)
    pc,po,pr,leaders = failed_promotion(snapshot,promotion)
    fc,fo,fr = failed_prefix(snapshot,prefix)
    require(timestamp(no['finished_utc'])<=timestamp(po['started_utc']) and timestamp(po['finished_utc'])<=timestamp(fo['started_utc']),'wrong predecessor serial chronology')
    inputs={}
    for path,digest in native['command_inputs_sha256'].items():
        snapshot.file(path,digest); _,canonical=snapshot.bind(path); inputs[str(canonical)]=digest
    require(same_json(nr['inputs'],inputs) and same_json(nr['policy'],native['runner_policy']),'native planned command/resource identity differs')
    return {'native':{'collection':nc,'outcome':no,'leaders':[nr['leader']],'status':'failed_on_upstream_admitted_declarations','proof_acceptance':False},
            'promotion694':{'collection':pc,'outcome':po,'leaders':leaders,'status':'failed_before_kernel','proof_acceptance':False},
            'prefix1713':{'collection':fc,'outcome':fo,'leaders':[fr['leader']],'status':'preparation_failed_before_build_or_kernel','proof_acceptance':False}}


def failed_promotion_v2(snapshot, gate):
    """Only the exact preserved failed694 scheduling boundary; never a kernel."""
    for path,digest in gate['failure_control_sha256'].items():snapshot.file(path,digest)
    collection=snapshot.json(gate['collection_path'],gate['actual_terminal_collection_sha256'])
    outcome=snapshot.json(gate['outcome_path'],gate['actual_terminal_outcome_sha256'])
    require(collection['schema']==gate['collection_schema'],'wrong694collection schema')
    integer(collection['session_id'],'694collected session',expected=84318)
    returned=collection['tool_result']
    integer(returned['exit_code'],'694collected exit',expected=1)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing694terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid694terminal duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'694collected output differs')
    require(outcome['schema']==gate['outcome_schema'] and outcome['command_argv']==gate['argv'] and outcome['outer_log']==gate['outer_log'],'694outcome identity differs')
    integer(outcome['outer_exit_code'],'694outer exit',expected=1)
    request=snapshot.json(gate['request_path'],gate['expected_request_sha256'])
    require(same_json(request,gate['expected_request']) and outcome['expected_request_sha256']==gate['expected_request_sha256'],'694planned request differs')
    result=snapshot.json(gate['result_path'],gate['actual_failed_result_sha256'])
    require(result['schema']=='rocq_partial_extension_result_v3' and result['status']=='not_passed' and result['driver_sha256']==gate['driver_sha256'],'694result is not exact failed driver')
    require(same_json(result['resource_contract'],request['resource_contract']) and result['partial_certificate_sha256']==request['partial_result_sha256'],'694result request linkage differs')
    require(type(result['exception']) is str and result['exception'],'694failure exception missing')
    require('kernel_receipt' not in result and 'recursive_kernel_checked' not in result and 'assumption_categories' not in result,'failed694must not claim kernel success')
    require(len(result['commands'])==40 and all(row['label']!='recursive_kernel' for row in result['commands']),'unexpected694command history/kernel')
    last=result['commands'][-1]
    require(same_json(last,gate['failed_command_reference']),'694failed last command differs')
    path=Path(last['receipt'])
    require(path.name=='receipt.json' and path.parent.parent==Path(gate['build'])/'evidence','694failed receipt outside generation')
    receipt=snapshot.json(path,last['receipt_sha256'])
    integer(receipt['schema'],'694runner schema',expected=1)
    integer(receipt['exit_code'],'694runner exit',expected=1)
    require(receipt['status']=='command_failed' and receipt['failure']=='RuntimeError: nonzero command exit','694not expected compile failure')
    require('outputs' not in receipt and 'stop_action' not in receipt and 'emergency_stop' not in receipt,'694failure is not ordinary nonzero compiler exit')
    require(receipt['command']==gate['failed_compile_argv'] and receipt['cwd']==gate['build'] and receipt['runner_sha256']==RUNNER_SHA,'694failed compiler identity differs')
    require(same_json(receipt['policy'],gate['failed_compile_policy']),'694failed compiler policy differs')
    require(receipt['inputs'].get(gate['request_path'])==gate['expected_request_sha256'],'694compiler did not bind planned request')
    require(receipt['inputs'].get(gate['failed_source']['staged_path'])==gate['failed_source']['historical_sha256'],'694failed staged source pin differs')
    require(receipt['expected_outputs']==[str(Path(gate['build'])/'AguaLArenaTypedNamePersistentOps.vo')],'694wrong attempted output')
    initial=snapshot.json(path.with_name('request.json'),receipt['evidence_files']['request.json'])
    integer(initial['schema'],'694initial schema',expected=1)
    require(initial['status']=='not_started' and initial['exit_code'] is None and initial['failure'] is None,'694wrong initial compiler request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(initial[key],receipt[key]),'694request/receipt mismatch: '+key)
    snapshot.file(path.with_name('command.log'),receipt['evidence_files']['command.log'])
    diagnosis=snapshot.json(gate['failure_diagnosis_path'],gate['failure_control_sha256'][gate['failure_diagnosis_path']])
    require(diagnosis['schema']=='persistent_string_promotion_failed_generation_preservation_v2','wrong694preservation schema')
    require(diagnosis['status']=='failed_generation_bytes_metadata_and_complete_archive_readback_preserved_before_repair','694failure not preserved')
    integer(diagnosis['outer_exit_code'],'694diagnosis exit',expected=1)
    integer(diagnosis['outer_session'],'694diagnosis session',expected=84318)
    for key,value in (('successful_markers',614),('original_partial_reuse',577),('fresh_compiles',37)):
        integer(diagnosis[key],'694preserved '+key,expected=value)
    require(diagnosis['kernel_executed'] is False and diagnosis['usable_as_origin'] is False and diagnosis['whole_generation_preserved'] is True and diagnosis['originals_unchanged'] is True,'694preservation scope differs')
    require(diagnosis['source_before_sha256']==gate['failed_source']['historical_sha256'] and diagnosis['pins'][gate['failed_source']['historical_repository_label']]==gate['failed_source']['historical_sha256'],'694historical source preservation differs')
    for name in ('request_path','result_path','collection_path','outcome_path','recorded_absence_path'):
        require(diagnosis['pins'][gate[name]]==gate['failure_control_sha256'][gate[name]],'694diagnosis terminal pin differs: '+name)
    require(diagnosis['pins'][str(path)]==last['receipt_sha256'],'694diagnosis failed receipt differs')
    absence=snapshot.json(gate['recorded_absence_path'],gate['failure_control_sha256'][gate['recorded_absence_path']])
    require(absence['schema']==gate['recorded_absence_schema'],'wrong694absence schema')
    require(same_json(absence['result'],{'path':gate['result_path'],'sha256':gate['actual_failed_result_sha256']}),'694absence result identity differs')
    require(len(absence['leaders'])==40,'694all40receipt leaders required')
    leaders=[]
    for index,(row,command) in enumerate(zip(absence['leaders'],result['commands'])):
        require(row['receipt']==command['receipt'] and row['receipt_sha256']==command['receipt_sha256'],'694absence command/receipt chain differs')
        prior=snapshot.json(row['receipt'],row['receipt_sha256'])
        require(same_json(prior['leader'],row['leader']),'694absence leader does not match actual receipt')
        integer(prior['schema'],'694prior runner schema',expected=1)
        integer(prior['exit_code'],'694prior exit',expected=0 if index<39 else 1)
        require(prior['status']==('command_passed_not_proof_accepted' if index<39 else 'command_failed'),'694prior terminal status differs')
        require(prior['proof_acceptance'] is False and prior['full_port_complete'] is False,'694prior receipt claims acceptance')
        leader=prior['leader']
        for key in ('pid','pgrp','start_ticks'):integer(leader[key],'694leader '+key,positive=True)
        require(leader['pid']==leader['pgrp'],'694group leader differs')
        leaders.append(leader)
    validate_absence(absence,leaders,gate['recorded_absence_observation_count'])
    times=[receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']]
    times=[timestamp(value) for value in times]
    require(times==sorted(times),'694terminal/absence chronology differs')
    for row in (collection,outcome,result,receipt,initial,absence,diagnosis):
        require(row['proof_acceptance'] is False and row['full_port_complete'] is False,'694scheduling record claims acceptance')
    require(diagnosis['pins'][gate['outer_log']]==gate['outer_log_sha256'],'V2 preserved outer log pin differs')
    return collection,outcome,receipt,leaders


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


def collected_pair(snapshot, collection_path, collection_sha, outcome_path, outcome_sha, session, exit_code, collection_schema, outcome_schema):
    collection=snapshot.json(collection_path,collection_sha);outcome=snapshot.json(outcome_path,outcome_sha)
    require(collection['schema']==collection_schema and outcome['schema']==outcome_schema,'terminal schema differs')
    integer(collection['session_id'],'terminal session',expected=session)
    require(collection['tool']=='write_stdin','terminal was not explicitly collected')
    integer(collection['arguments']['session_id'],'collected argument session',expected=session)
    returned=collection['tool_result'];integer(returned['exit_code'],'collected exit',expected=exit_code)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid collection duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'collected terminal output differs')
    integer(outcome['outer_exit_code'],'outer terminal exit',expected=exit_code)
    require(timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'collection predates terminal')
    false_flags(collection,outcome)
    return collection,outcome


def preserved_v2(snapshot, gate):
    descriptor=gate['preservation_collection'];record=snapshot.json(descriptor['path'],descriptor['sha256'])
    require(record['schema']=='persistent_string_promotion_generation2_failure_preservation_collection_v1','wrong generation2 preservation collection')
    integer(record['start']['tool_result']['session_id'],'preservation start session',expected=63652)
    integer(record['terminal']['arguments']['session_id'],'preservation collection session',expected=63652)
    require(record['terminal']['tool']=='write_stdin','preservation not explicitly collected')
    result=record['terminal']['tool_result'];integer(result['exit_code'],'preservation exit',expected=0)
    require(type(result['chunk_id']) is str and result['chunk_id'],'preservation terminal chunk absent')
    output=strict_json_loads(result['output'])
    require(set(output)=={'manifest','manifest_sha256','archive','members'},'wrong preservation terminal fields')
    require(output['manifest']==gate['failure_diagnosis_path'] and output['manifest_sha256']==gate['failure_control_sha256'][gate['failure_diagnosis_path']],'preservation manifest differs')
    diagnosis=snapshot.json(output['manifest'],output['manifest_sha256'])
    require(same_json(output['archive'],diagnosis['archive']) and same_json(output['members'],diagnosis['members']),'preservation archive descriptor differs')
    integer(output['members'],'preserved members',expected=12325)
    require(diagnosis['whole_generation_preserved'] is True and diagnosis['originals_unchanged'] is True and diagnosis['usable_as_origin'] is False,'wrong preservation disposition')
    # Archive paths and old repository source labels remain descriptors only.
    false_flags(record,diagnosis)
    return record


def hol_precommand(snapshot, gate, prior_leaders):
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],18897,1,'hol_remaining100_actual_outer_session_collection_v5','hol_remaining100_actual_outer_outcome_v5')
    require(outcome['status']=='producer_failed' and outcome['producer_exit_code']==1 and type(outcome['producer_exit_code']) is int,'wrong HOL refusal')
    require(same_json(outcome['command_argv'],gate['expected_argv']) and outcome['producer_plan_sha256']==gate['producer_plan_sha256'],'wrong HOL producer identity')
    diagnosis=snapshot.json(gate['diagnosis'],gate['pins'][gate['diagnosis']]);start=snapshot.json(gate['start'],gate['pins'][gate['start']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    require(diagnosis['schema']=='hol_remaining100_root_precommand_failure_observation_v1','wrong HOL diagnosis')
    integer(diagnosis['session_id'],'HOL diagnosed session',expected=18897);integer(diagnosis['outer_exit_code'],'HOL diagnosed exit',expected=1)
    integer(diagnosis['actual_recipe_commands_started'],'HOL recipe commands',expected=0);integer(diagnosis['expected_recipe_commands'],'HOL planned commands',expected=106)
    require(diagnosis['proof_receipt_created'] is False and diagnosis['failure']=='unrecorded selected-toolchain artifact' and diagnosis['failure_phase']=='prepare/predecessor before build mkdir and before guarded command loop','HOL refusal scope differs')
    require(diagnosis['checked_files'][outcome['outer_log']]==gate['log_sha256']==gate['pins'][gate['log']],'HOL retained log identity differs')
    require(absence['schema']=='hol_remaining100_precommand_failure_terminal_absence_v1','wrong HOL absence schema')
    integer(absence['launcher_pid'],'HOL launcher PID',positive=True)
    require(type(start['launcher_pid']) is int and absence['launcher_pid']==start['launcher_pid'] and absence['launcher_pid_absent'] is True,'HOL launcher identity differs')
    require(absence['hol_child_group_identity'] is None and absence['hol_child_group_identity_not_recorded'] is True,'invented HOL child group')
    exact_leaders(absence['leaders'],prior_leaders);require(len(prior_leaders)==79,'wrong pre-HOL group count')
    validate_absence(absence,prior_leaders,gate['observation_count'])
    require(same_json(absence['groups'],sorted(row['pgrp'] for row in prior_leaders)),'HOL recorded groups differ')
    require(all(row['pid']!=absence['launcher_pid'] for row in absence['observations']),'HOL launcher observed after terminal')
    require(prefix_timestamp(collection['recorded_utc'])<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc']),'HOL absence chronology differs')
    false_flags(diagnosis,start,absence)
    return {'collection':collection,'outcome':outcome,'absence_finished':absence['finished_utc'],'launcher_pid':absence['launcher_pid'],'leaders':[],'proof_acceptance':False}


def completed_prefix_metadata(snapshot, gate, prior_leaders):
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],gate['session_id'],0,gate['collection_schema'],gate['outcome_schema'])
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']]);initial=snapshot.json(gate['request'],gate['pins'][gate['request']]);terminal=snapshot.json(gate['terminal'],gate['pins'][gate['terminal']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    for record in (receipt,initial):integer(record['schema'],'completed runner schema',expected=1)
    integer(receipt['exit_code'],'completed runner exit',expected=0)
    require(receipt['status']=='command_passed_not_proof_accepted' and receipt['failure'] is None,'prefix command did not complete normally')
    require('stop_action' not in receipt and 'emergency_stop' not in receipt,'prefix resource stop')
    require(initial['status']=='not_started' and initial['failure'] is None and initial['exit_code'] is None,'wrong prefix initial request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(receipt[key],initial[key]),'completed prefix request/receipt differs: '+key)
    require(receipt['runner_sha256']==RUNNER_SHA and receipt['cwd']==str(ROOT) and same_json(receipt['command'],gate['expected_argv']),'completed prefix runner identity differs')
    require(same_json(receipt['policy'],gate['expected_policy']) and same_json(receipt['inputs'],gate['expected_inputs']),'completed prefix input/resource descriptors differ')
    require(same_json(receipt['outputs'],gate['expected_outputs']) and same_json(receipt['expected_outputs'],gate['expected_output_paths']),'completed prefix output descriptors differ')
    require(same_json(receipt['evidence_files'],gate['raw_evidence_sha256']),'completed prefix raw receipt set differs')
    require(terminal['schema']==gate['terminal_schema'] and absence['schema']==gate['absence_schema'],'wrong completed prefix metadata schema')
    integer(terminal['session_id'],'completed prefix terminal session',expected=gate['session_id']);integer(terminal['outer_exit_code'],'completed prefix terminal exit',expected=0)
    require(terminal['usable_as_origin'] is False and same_json(terminal['receipt'],gate['receipt_identity']),'prefix preparation/audit is not an origin')
    require(same_json(absence['receipt'],gate['receipt_identity']) and gate['receipt_identity']['sha256']==gate['pins'][gate['receipt']],'completed prefix receipt identity differs')
    require(same_json(absence['leader'],receipt['leader']),'completed prefix leader differs')
    leaders=prior_leaders+[receipt['leader']];require(len(leaders)==gate['group_count'],'completed prefix group count differs');exact_leaders(absence['leaders'],leaders)
    validate_absence(absence,leaders,gate['observation_count']);require(same_json(absence['groups'],sorted(row['pgrp'] for row in leaders)),'completed prefix group vector differs')
    times=[timestamp(receipt['started_utc']),timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),prefix_timestamp(collection['recorded_utc']),timestamp(absence['started_utc']),timestamp(absence['finished_utc'])]
    require(times==sorted(times) and timestamp(outcome['started_utc'])<=times[0],'completed prefix chronology differs')
    if gate['kind']=='preparation':
        require(outcome['actual_proof_execution'] is False and collection['actual_proof_execution'] is False and terminal['actual_kernel_execution'] is False,'preparation claims proof execution')
        require(same_json(outcome['command_argv'],gate['expected_outer_argv']) and outcome['outer_log']==gate['outer_log_descriptor'],'preparation outer identity differs')
        require(same_json(terminal['outputs'],receipt['outputs']),'preparation terminal outputs differ')
    else:
        require(gate['kind']=='readonly_audit' and outcome['usable_as_origin'] is False,'unknown completed-prefix boundary')
        integer(terminal['actual_dependency_compiler_or_kernel_commands'],'readonly audit proof commands',expected=0)
        require(outcome['runner_status']==receipt['status'] and outcome['receipt_sha256']==gate['receipt_identity']['sha256'] and str(Path(outcome['attempt'])/'receipt.json')==gate['receipt_identity']['path'],'audit outcome receipt differs')
        require(terminal['report']['sha256']==receipt['outputs'][terminal['report']['path']],'audit report descriptor differs')
    false_flags(receipt,initial,terminal,absence)
    return {'collection':collection,'outcome':outcome,'leader':receipt['leader'],'leaders':[receipt['leader']],'absence_finished':absence['finished_utc'],'proof_acceptance':False,'usable_as_origin':False}


def descriptor(snapshot, value):
    require(type(value) is dict and set(value)=={'path','sha256'},'wrong root-gate descriptor')
    require(type(value['path']) is str and Path(value['path']).is_absolute(),'root-gate path not absolute')
    require(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}',value['sha256']) is not None,'root-gate digest invalid')
    return snapshot.json(value['path'],value['sha256'])


def predecessors_before_execute(snapshot, plan):
    previous=legacy_predecessors(snapshot,plan)
    legacy_leaders=[leader for row in previous.values() for leader in row['leaders']]
    gate=plan['predecessors']['promotion694v2'];collection,outcome,receipt,leaders=failed_promotion_v2(snapshot,gate);preservation=preserved_v2(snapshot,gate)
    require(timestamp(previous['prefix1713']['outcome']['finished_utc'])<=timestamp(outcome['started_utc']),'V2 started before legacy preparation terminal')
    require(prefix_timestamp(collection['recorded_utc'])<=prefix_timestamp(preservation['recorded_utc']),'V2 preservation predates collection')
    all_leaders=legacy_leaders+leaders;leader_union(all_leaders);require(len(all_leaders)==79,'legacy plus V2 group count differs')
    hol=hol_precommand(snapshot,plan['predecessors']['hol18897'],all_leaders)
    require(prefix_timestamp(preservation['recorded_utc'])<=timestamp(hol['outcome']['started_utc']),'HOL started before failed-generation preservation')
    prep=completed_prefix_metadata(snapshot,plan['predecessors']['prefix28530'],all_leaders)
    require(timestamp(hol['outcome']['finished_utc'])<=timestamp(prep['outcome']['started_utc']),'preparation started before HOL terminal')
    all_leaders+=prep['leaders'];audit=completed_prefix_metadata(snapshot,plan['predecessors']['audit38403'],all_leaders)
    require(timestamp(prep['outcome']['finished_utc'])<=timestamp(audit['outcome']['started_utc']),'audit started before preparation terminal')
    all_leaders+=audit['leaders'];require(len(all_leaders)==81,'baseline must include81groups')
    return {'legacy':previous,'failed694v2':{'collection':collection,'outcome':outcome,'leaders':leaders,'preservation':preservation,'proof_acceptance':False},'hol18897':hol,'prefix28530':prep,'audit38403':audit,'leaders':all_leaders,'required_absent_pids':[hol['launcher_pid']],'latest_absence_finished':audit['absence_finished'],'proof_acceptance':False,'full_port_complete':False}


def failed_execute53314(snapshot, gate, previous):
    """Exact collected failed-prefix scheduling boundary; not a kernel result."""
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection=snapshot.json(gate['collection'],gate['pins'][gate['collection']])
    outcome=snapshot.json(gate['outcome'],gate['pins'][gate['outcome']])
    require(set(collection)=={'schema','session_id','collected_by_root_utc','retained_result','full_port_complete'} and
            collection['schema']=='prefix1713_execute_exact_tool_collection_v2','wrong53314 exact collection')
    integer(collection['session_id'],'53314 collected session',expected=53314)
    returned=collection['retained_result']
    integer(returned['exit_code'],'53314 collected exit',expected=1)
    require(type(returned['chunk_id'])is str and returned['chunk_id'],'missing53314 terminal chunk')
    require(type(returned['wall_time_seconds'])in(int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid53314 terminal duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'53314 collected stdout differs')
    require(outcome['schema']=='prefix1713_actual_execute_outer_outcome_v2' and
            same_json(outcome['command_argv'],gate['expected_argv']) and outcome['outer_log']==gate['original_outer_log'],'wrong53314 outer identity')
    integer(outcome['outer_exit_code'],'53314 outer exit',expected=1)
    require(collection['full_port_complete']is False and outcome['usable_as_origin']is False,'53314 claims acceptance')
    result=snapshot.json(gate['result'],gate['pins'][gate['result']])
    require(result['schema']=='rocq_failed_main_prefix_kernel_result_v3' and result['status']=='not_passed' and
            result['usable_as_origin']is False and type(result['exception'])is str and result['exception'],'53314 wrong failed result')
    require(same_json(result['commands'],gate['expected_commands']) and len(result['commands'])==1 and
            result['commands'][0]['label']=='coqdep_sort','53314 unexpected command/kernel history')
    require(not any(k in result for k in ('kernel_receipt','kernel_result','assumption_categories','recursive_kernel_checked')),'53314 falsely claims kernel')
    for name in ('producer_sha256','common_sha256','request_sha256','preflight_sha256'):
        require(result[name]==gate['result_bindings'][name],'53314 failed result binding differs: '+name)
    reference=result['commands'][0]
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']])
    require(reference['receipt']==gate['original_receipt'] and reference['receipt_sha256']==gate['pins'][gate['receipt']],'53314 receipt descriptor differs')
    integer(receipt['schema'],'53314 runner schema',expected=1);integer(receipt['exit_code'],'53314 coqdep exit',expected=0)
    require(receipt['status']=='command_passed_not_proof_accepted' and receipt['failure']is None and
            receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','53314 not completed coqdep')
    require(same_json(receipt['command'],gate['expected_child_argv']) and receipt['cwd']==gate['expected_cwd'] and
            same_json(receipt['policy'],gate['expected_child_policy']),'53314 child identity differs')
    require(receipt['outputs']=={} and receipt['expected_outputs']==[],'53314 unexpected coqdep outputs')
    validate_leader(receipt['leader'])
    diagnosis=snapshot.json(gate['diagnosis'],gate['pins'][gate['diagnosis']])
    require(diagnosis['schema']=='prefix1713_execute_root_failure_observation_v2','wrong53314 diagnosis')
    integer(diagnosis['session_id'],'53314 diagnosed session',expected=53314);integer(diagnosis['outer_exit_code'],'53314 diagnosed exit',expected=1)
    integer(diagnosis['actual_commands_started'],'53314 command count',expected=1);integer(diagnosis['coqdep_exit_code'],'53314 diagnosed coqdep',expected=0)
    require(same_json(diagnosis['actual_command_labels'],['coqdep_sort']) and diagnosis['kernel_started']is False and
            diagnosis['adjacency_started']is False and diagnosis['usable_as_origin']is False,'53314 diagnosis claims proof/second command')
    require(diagnosis['receipt']==gate['original_receipt'] and diagnosis['receipt_sha256']==reference['receipt_sha256'] and
            diagnosis['result_sha256']==gate['pins'][gate['result']],'53314 diagnosis linkage differs')
    require(diagnosis['checked_files'][gate['original_outer_log']]==gate['pins'][gate['log']],'53314 retained log hash differs')
    absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    require(absence['schema']=='prefix1713_execute_failure_terminal_absence_v2' and absence['usable_as_origin']is False,'wrong53314 absence scope')
    integer(absence['launcher_pid'],'53314 launcher pid',positive=True)
    require(absence['launcher_pid']==gate['launcher_pid'] and absence['launcher_pid_absent']is True,'53314 launcher identity differs')
    leaders=list(previous['leaders'])+[receipt['leader']]
    require(len(leaders)==82,'wrong53314 complete group count');exact_leaders(absence['leaders'],leaders)
    validate_absence(absence,leaders,gate['observation_count'])
    require(same_json(absence['groups'],sorted(r['pgrp']for r in leaders)),'wrong53314 group vector')
    require(all(r['pid']not in previous['required_absent_pids']+[absence['launcher_pid']]for r in absence['observations']),'prior launcher still observed')
    times=[timestamp(previous['latest_absence_finished']),timestamp(outcome['started_utc']),timestamp(receipt['started_utc']),
           timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),timestamp(collection['collected_by_root_utc']),
           timestamp(absence['started_utc']),timestamp(absence['finished_utc'])]
    require(times==sorted(times),'53314 terminal/receipt/absence chronology differs')
    false_flags(outcome,result,receipt,diagnosis,absence)
    return {'collection':collection,'outcome':outcome,'leaders':[receipt['leader']],
            'launcher_pid':absence['launcher_pid'],'absence_finished':absence['finished_utc'],
            'status':'failed_after_coqdep_sort_before_adjacency_or_kernel','proof_acceptance':False,'full_port_complete':False}


def predecessors(snapshot, plan):
    previous=predecessors_before_execute(snapshot,plan)
    last=failed_execute53314(snapshot,plan['predecessors']['execute53314'],previous)
    return {**previous,'execute53314':last,'leaders':previous['leaders']+last['leaders'],
            'required_absent_pids':previous['required_absent_pids']+[last['launcher_pid']],
            'latest_absence_finished':last['absence_finished']}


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


def root_scheduling_gate(snapshot, plan, path, digest, previous):
    require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'root scheduling SHA required')
    path=canonical_gate_path(snapshot,path)
    gate=snapshot.json(path,digest)
    fields={'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc','plan','launcher',
            'producer_plan','command_argv','resource_policy','destinations','baseline_execute_absence','intervening_jobs',
            'fresh_root_absence','proof_acceptance','full_port_complete'}
    require(type(gate)is dict and set(gate)==fields,'wrong HOL scheduling gate fields')
    require(gate['schema']=='hol_remaining100_root_one_shot_schedule_v1' and gate['issuer']=='root','root-only HOL scheduling gate required')
    require(gate['one_shot']is True and gate['serial_slot_assigned']is True and gate['all_intervening_jobs_listed']is True,'latest root slot not explicitly assigned')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'gate selects another HOL plan')
    require(type(gate['launcher'])is dict and set(gate['launcher'])=={'path','sha256'} and
            gate['launcher']['path']==str(Path(__file__).absolute()) and
            type(gate['launcher']['sha256'])is str and re.fullmatch('[0-9a-f]{64}',gate['launcher']['sha256'])is not None,'gate selects another launcher')
    snapshot.file(__file__,gate['launcher']['sha256'])
    require(same_json(gate['producer_plan'],{'path':str(CLOUD/'remaining100-linux-plan-v3.json'),'sha256':plan['producer_plan_sha256']}) and
            same_json(gate['command_argv'],plan['argv']) and same_json(gate['resource_policy'],plan['resource_policy']),'gate producer/argv/resource identity differs')
    require(same_json(gate['destinations'],{'build':str(BUILD),'evidence':str(EVIDENCE),'log':str(LOG),'outer_evidence':str(OUT)}),'gate destination identity differs')
    baseline=plan['predecessors']['execute53314']
    require(same_json(gate['baseline_execute_absence'],{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}),'gate baseline53314 absence differs')
    require(type(gate['intervening_jobs'])is list,'missing intervening-job list')
    leaders=list(previous['leaders']);absent_pids=list(previous['required_absent_pids']);last=timestamp(previous['latest_absence_finished']);sessions=set()
    for job in gate['intervening_jobs']:
        fields={'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs','unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed'}
        require(type(job)is dict and set(job)==fields,'wrong later-job fields')
        require(job['all_command_receipts_listed']is True,'every later receipt must be root-enumerated')
        session=integer(job['session_id'],'later session',positive=True);require(session not in sessions,'duplicate later session');sessions.add(session)
        exit_code=integer(job['exit_code'],'later exit');require(exit_code in (0,1),'later terminal exit outside selected contract')
        collection=descriptor(snapshot,job['collection']);outcome=descriptor(snapshot,job['outcome'])
        require(collection['schema']==job['collection_schema'] and outcome['schema']==job['outcome_schema'],'later terminal schema differs')
        integer(collection['session_id'],'later collected session',expected=session);integer(collection['arguments']['session_id'],'later collection argument',expected=session)
        require(collection['tool']=='write_stdin','later job not explicitly collected')
        returned=collection['tool_result'];integer(returned['exit_code'],'later collected exit',expected=exit_code);integer(outcome['outer_exit_code'],'later outcome exit',expected=exit_code)
        require(type(returned['chunk_id'])is str and returned['chunk_id'],'later terminal chunk absent')
        require(type(returned['wall_time_seconds'])in(int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid later duration')
        require(same_json(strict_json_loads(returned['output']),outcome),'later collected output differs');false_flags(collection,outcome)
        require(last<=timestamp(outcome['started_utc'])<=timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'later collection chronology differs')
        last=prefix_timestamp(collection['recorded_utc'])
        require(type(job['receipt_refs'])is list and type(job['unrecorded_child_group_identity'])is bool,'later receipt identity types differ')
        if job['receipt_refs']:
            require(job['unrecorded_child_group_identity']is False,'recorded identity marked unrecorded')
            for ref in job['receipt_refs']:
                receipt=descriptor(snapshot,ref);integer(receipt['schema'],'later runner schema',expected=1);integer(receipt['exit_code'],'later runner exit')
                require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','later receipt not selected runner scope')
                require(receipt['status']in('command_passed_not_proof_accepted','command_failed','resource_stopped') and
                        ((receipt['exit_code']==0)==(receipt['status']=='command_passed_not_proof_accepted')),'later runner not consistently terminal')
                require(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=timestamp(outcome['finished_utc']),'later receipt chronology differs')
                validate_leader(receipt['leader']);leaders.append(receipt['leader']);false_flags(receipt)
        else:
            require(job['unrecorded_child_group_identity']is True,'missing later receipt identity not explicit')
            require(session not in plan['root_gate_contract']['required_recorded_receipt_sessions'],'known guarded job receipt is missing')
        integer(job['launcher_pid'],'later launcher PID',positive=True);absent_pids.append(job['launcher_pid'])
    require(set(plan['root_gate_contract']['required_intervening_sessions'])<=sessions,'known archive12663 or later required job not collected')
    leader_union(leaders)
    absence=descriptor(snapshot,gate['fresh_root_absence'])
    require(absence['schema']=='hol_remaining100_root_one_shot_absence_v1','wrong fresh root absence schema');exact_leaders(absence['leaders'],leaders)
    require(type(absence['observations'])is list and absence['observations'],'empty root absence')
    validate_absence(absence,leaders,len(absence['observations']))
    require(same_json(absence['groups'],sorted(r['pgrp']for r in leaders)),'root absence group union differs')
    require(all(r['pid']not in absent_pids for r in absence['observations']),'prior launcher observed in root absence')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=timestamp(gate['issued_utc']),'root gate issued before collection/absence')
    false_flags(gate,absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],'intervening_sessions':sorted(sessions),
            'leaders':leaders,'required_absent_pids':absent_pids,'proof_acceptance':False,'full_port_complete':False,
            'scope':'Root attests complete later-job enumeration and assigns this one-shot slot; no proof or automatic readiness claim.'}


def preflight(snapshot, gate_path, gate_sha):
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    review=snapshot.json(plan['root_review']['path'],plan['root_review']['sha256'])
    require(review['schema']=='hol_remaining100_v3_root_source_review' and review['source_review_passed']is True and
            review['same_recipe_and_resource_limits_except_fresh_paths']is True and
            review['current_installed_payloads_rehashed']is False,'wrong V3 root source review')
    integer(review['checked_inputs'],'root V3 input count',expected=187);require(len(review['checked_files'])==187,'wrong root V3 checked set')
    false_flags(review)
    for path,digest in review['checked_files'].items():snapshot.file(path,digest)
    prior_review=snapshot.json(plan['resource_basis_root_review']['path'],plan['resource_basis_root_review']['sha256'])
    require(prior_review['resource_proposal_approved']is True and prior_review['actual_execution_authorized']is False and
            prior_review['full_port_complete']is False,'wrong unchanged resource approval basis')
    snapshot.file(__file__)
    producer_plan=snapshot.json(CLOUD/'remaining100-linux-plan-v3.json',plan['producer_plan_sha256'])
    require(same_json(producer_plan['launch_argv'],plan['argv']) and producer_plan['build_dir']==str(BUILD) and
            producer_plan['evidence_dir']==str(EVIDENCE),'changed exact V3 producer launch')
    for path,digest in producer_plan['source_and_helper_pins'].items():snapshot.file(path,digest)
    data=contract.load_contract(snapshot)
    for source in data['sources']:snapshot.file(source['source'],source['source_sha256'])
    contract.check_tool_identities(snapshot,data)
    observations=snapshot.json(CLOUD/'evidence/hol-remaining100-source-v1/interpreter-chain.json',plan['interpreter_observation_sha256'])
    for row in observations['selected_executables']:
        if 'shebang'in row:
            content=snapshot.read(row['supplied_path'],row['sha256'])
            require(content.split(b'\n',1)[0].decode('ascii')==row['shebang'],'selected bytecode interpreter changed')
    python=plan['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    for name,value in env.items():
        if value and (name in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','PYTHONSTARTUP')or name.startswith(('LD_','DYLD_'))):
            raise ValueError('unsupported active launch override: '+name)
    require(shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and
            str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'Python interpreter identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan);gate=root_scheduling_gate(snapshot,plan,gate_path,gate_sha,previous)
    memory=linux_job.memory_sample()
    require(type(memory['effective_headroom_bytes'])is int and memory['effective_headroom_bytes']>=8*1024**3,'actual headroom below8GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)}
    require(all(type(v)is int and v>=4*1024**3 for v in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,EVIDENCE,LOG))
    for parent in (BUILD.parent,EVIDENCE.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    bindings=snapshot.finish()
    # No provenance callbacks follow: fresh current process observation is last.
    groups=scan_groups(gate['leaders'])
    if any(r['pid']in gate['required_absent_pids']for r in groups['observations']):
        groups['errors'].append({'error':'prior launcher PID remains'});raise GroupScanRefusal(groups)
    return plan,env,{'schema':'hol_remaining100_actual_launch_preflight_v6','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':gate,'prior_group_scan':groups,
        'memory':memory,'minimum_headroom_bytes':8*1024**3,'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,
        'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],'source_modules':100,'exact_exports':516,'prospective_math_prefix':342,
        'current_full_toolchain_reauthentication_delegated_to_reviewed_V3_producer':True,
        'proof_acceptance':False,'full_port_complete':False,'scope':'One-shot scheduling only; actual106commands and completed proof audit remain separate.'}


def main():
    optimization_guard()
    parser=argparse.ArgumentParser()
    parser.add_argument('--root-scheduling-gate',required=True)
    parser.add_argument('--root-scheduling-gate-sha256',required=True)
    args=parser.parse_args()
    fresh((BUILD,EVIDENCE,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'hol_remaining100_outer_start_v6','recorded_utc':utc(),'launcher_pid':os.getpid(),
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False})
    started=utc();child_exit=None;plan=None
    try:
        plan,env,record=preflight(Snapshot(),args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,EVIDENCE,LOG))
        with LOG.open('x')as stream:
            child_exit=subprocess.call(plan['argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env)
            stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');status='producer_exited_zero_not_proof_accepted'if child_exit==0 else'producer_failed';outer_exit=child_exit
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'hol_remaining100_outer_failure_v6','recorded_utc':utc(),'exception':traceback.format_exc(),
            'producer_exit_code':child_exit,'prior_group_scan':error.report if isinstance(error,GroupScanRefusal)else None,
            'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'hol_remaining100_actual_outer_outcome_v6','started_utc':started,'finished_utc':utc(),'status':status,
        'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),'command_argv':None if plan is None else plan['argv'],
        'producer_plan_sha256':'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1',
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)



if __name__ == '__main__':
    main()
