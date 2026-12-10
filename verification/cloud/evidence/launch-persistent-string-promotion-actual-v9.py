"""Separate 694 V4 outer launcher V6; root-issued one-shot scheduling only."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import traceback

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v6.json'
PLAN_SHA = '05d2c445927b22f3e89b2cdd2d86f2598ca6d637ca2483edd8dad52c199ad9be'
OUT = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v4'
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v4')
LOG = Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log')
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
SNAPSHOT_SHA = '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'


def load_helpers():
    """No imports from proof producers or other launchers."""
    for name, digest in (('hol_remaining100_snapshot_v2.py', SNAPSHOT_SHA), ('linux_job.py', RUNNER_SHA)):
        if hashlib.sha256((CLOUD/name).read_bytes()).hexdigest() != digest:
            raise RuntimeError('frozen scheduling helper changed: '+name)
    sys.path.insert(0, str(CLOUD))
    import hol_remaining100_snapshot_v2 as snapshot_module
    import linux_job
    return snapshot_module, linux_job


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


def scan_groups(leaders, proc=Path('/proc')):
    for leader in leaders: validate_leader(leader)
    groups = {leader['pgrp'] for leader in leaders}
    report = {'started_utc':utc(),'groups':sorted(groups),'observations':[],'members':[],'errors':[],'disappeared':[]}
    for path in proc.iterdir():
        if not path.name.isdigit(): continue
        try:
            require(re.fullmatch(r'[1-9][0-9]*',path.name) is not None, 'invalid process directory pid')
            row = parse_proc_stat((path/'stat').read_text(), int(path.name))
            report['observations'].append(row)
            if row['pgrp'] in groups: report['members'].append(row)
        except (FileNotFoundError,ProcessLookupError): report['disappeared'].append(int(path.name))
        except Exception as error: report['errors'].append({'pid':path.name,'error':str(error)})
    report['finished_utc']=utc()
    if not report['observations'] or report['members'] or report['errors'] or report['disappeared'] or len({row['pid'] for row in report['observations']})!=len(report['observations']):
        error=ValueError('prior group present or incomplete/invalid/duplicate process observation')
        error.scan_report=report
        raise error
    return report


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


def optimization_guard(flags=None, environment=None):
    flags = sys.flags if flags is None else flags
    environment = os.environ if environment is None else environment
    if flags.optimize != 0 or environment.get('PYTHONOPTIMIZE'):
        raise RuntimeError('Python optimization is forbidden for launcher and proof driver')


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


def historical_predecessors(snapshot, plan):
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


def root_scheduling_gate(snapshot, plan, path, digest, previous):
    require(type(digest) is str and re.fullmatch('[0-9a-f]{64}',digest) is not None,'root scheduling gate SHA required')
    path=canonical_gate_path(snapshot,path)
    gate=snapshot.json(path,digest)
    keys={'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc','plan','launcher','recipe_sha256','expected_request_sha256','concrete_recipe','command_argv','resource_contract','destinations','baseline_preservation_absence','intervening_jobs','fresh_root_absence','proof_acceptance','full_port_complete'}
    require(type(gate) is dict and set(gate)==keys,'root scheduling gate fields differ')
    require(gate['schema']=='persistent_string_promotion_root_one_shot_schedule_v2' and gate['issuer']=='root','root-only scheduling gate required')
    require(gate['one_shot'] is True and gate['serial_slot_assigned'] is True and gate['all_intervening_jobs_listed'] is True,'root must explicitly assign latest one-shot slot')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'root gate selects another plan')
    require(type(gate['launcher']) is dict and gate['launcher'].get('path')==str(Path(__file__).absolute()) and set(gate['launcher'])=={'path','sha256'},'root gate selects another launcher')
    require(type(gate['launcher']['sha256']) is str and re.fullmatch('[0-9a-f]{64}',gate['launcher']['sha256']) is not None,'root launcher SHA invalid');snapshot.file(__file__,gate['launcher']['sha256'])
    require(gate['recipe_sha256']==plan['recipe']['sha256'] and gate['expected_request_sha256']==plan['expected_request_sha256'],'root gate recipe/request differs')
    require(same_json(gate['concrete_recipe'],plan['concrete_recipe']) and same_json(gate['command_argv'],plan['command_argv']) and same_json(gate['resource_contract'],plan['resource_contract']),'root gate concrete argv/resources differ')
    require(same_json(gate['destinations'],{'build':str(BUILD),'log':str(LOG),'outer_evidence':str(OUT)}),'root gate destinations differ')
    baseline=plan['predecessors']['preservation2664'];require(same_json(gate['baseline_preservation_absence'],{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}),'root gate baseline differs')
    require(type(gate['intervening_jobs']) is list,'root later-job list is required')
    leaders=list(previous['leaders']);absent_pids=list(previous['required_absent_pids']);last=timestamp(previous['latest_absence_finished']);sessions=set()
    for job in gate['intervening_jobs']:
        require(type(job) is dict and set(job)=={'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs','unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed','actual_command_count','root_precommand_diagnosis'},'later-job contract differs')
        require(job['all_command_receipts_listed'] is True,'root must enumerate every later command receipt')
        session=integer(job['session_id'],'later root session',positive=True);require(session not in sessions,'duplicate later session');sessions.add(session)
        exit_code=integer(job['exit_code'],'later root exit');require(exit_code in (0,1),'later-job exit outside reviewed scheduling contract')
        collection=descriptor(snapshot,job['collection']);outcome=descriptor(snapshot,job['outcome'])
        require(collection['schema']==job['collection_schema'] and outcome['schema']==job['outcome_schema'],'later terminal schema differs')
        integer(collection['session_id'],'later collected session',expected=session);integer(collection['arguments']['session_id'],'later collection argument',expected=session)
        require(collection['tool']=='write_stdin','later job was not explicitly collected');integer(collection['tool_result']['exit_code'],'later collected exit',expected=exit_code);integer(outcome['outer_exit_code'],'later outer exit',expected=exit_code)
        require(type(collection['tool_result']['chunk_id']) is str and collection['tool_result']['chunk_id'],'later collection chunk absent')
        require(type(collection['tool_result']['wall_time_seconds']) in (int,float) and 0<=collection['tool_result']['wall_time_seconds']<float('inf'),'invalid later collection duration')
        require(same_json(strict_json_loads(collection['tool_result']['output']),outcome),'later collected output differs');false_flags(collection,outcome)
        require(last<=timestamp(outcome['started_utc'])<=timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'later job chronology differs');last=prefix_timestamp(collection['recorded_utc'])
        require(type(job['receipt_refs']) is list and type(job['unrecorded_child_group_identity']) is bool,'later group record types differ')
        integer(job['actual_command_count'],'actual later command count');require(job['actual_command_count']==len(job['receipt_refs']),'later actual command/receipt count differs')
        if job['receipt_refs']:
            require(job['root_precommand_diagnosis']is None,'started job also claims precommand refusal')
            require(job['unrecorded_child_group_identity'] is False,'recorded group marked unrecorded')
            for ref in job['receipt_refs']:
                receipt=descriptor(snapshot,ref);integer(receipt['schema'],'later runner schema',expected=1);integer(receipt['exit_code'],'later runner exit')
                require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','later receipt wrong runner scope')
                require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped'),'later runner has no terminal status')
                require((receipt['exit_code']==0)==(receipt['status']=='command_passed_not_proof_accepted'),'later receipt status/exit differs')
                require(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=timestamp(outcome['finished_utc']),'later receipt chronology differs')
                validate_leader(receipt['leader']);leaders.append(receipt['leader']);false_flags(receipt)
        else:
            require(job['unrecorded_child_group_identity']is True and exit_code==1,'zero-receipt boundary must be an explicit failed precommand refusal')
            precommand_refusal(snapshot,job['root_precommand_diagnosis'],job)
        integer(job['launcher_pid'],'later launcher pid',positive=True);absent_pids.append(job['launcher_pid'])
    require(set(plan['root_gate_contract']['required_intervening_sessions'])<=sessions,'known intervening session remains uncollected')
    leader_union(leaders)
    absence=descriptor(snapshot,gate['fresh_root_absence'])
    require(absence['schema']=='persistent_string_promotion_root_one_shot_absence_v2','wrong root fresh absence schema');exact_leaders(absence['leaders'],leaders)
    require(type(absence['observations']) is list and len(absence['observations'])>0,'empty root absence');validate_absence(absence,leaders,len(absence['observations']))
    require(same_json(absence['groups'],sorted(row['pgrp'] for row in leaders)),'root absence groups differ')
    require(all(row['pid'] not in absent_pids for row in absence['observations']),'prior launcher PID observed in root absence')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=timestamp(gate['issued_utc']),'root gate issued before latest collection/absence')
    false_flags(gate,absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],'intervening_sessions':sorted(sessions),'leaders':leaders,'required_absent_pids':absent_pids,'root_assertion_scope':'Only root can attest complete intervening-job enumeration and assign this one-shot slot; no automatic readiness inference.','proof_acceptance':False,'full_port_complete':False}


def preservation_boundary2664(snapshot, plan, previous):
    """Root-retained completed boundary; archived generations are descriptors only."""
    gate=plan['predecessors']['preservation2664']
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],2664,0,'promotion_generation3_preservation_outer_session_collection_v1','promotion_generation3_preservation_outer_outcome_v1')
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']]);initial=snapshot.json(gate['request'],gate['pins'][gate['request']]);terminal=snapshot.json(gate['terminal'],gate['pins'][gate['terminal']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    for row in (receipt,initial):integer(row['schema'],'2664 runner schema',expected=1)
    integer(receipt['exit_code'],'2664 runner exit',expected=0)
    require(receipt['status']==outcome['runner_status']=='command_passed_not_proof_accepted' and receipt['failure'] is None,'2664 not passed preservation')
    require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','2664 wrong runner')
    require('stop_action' not in receipt and 'emergency_stop' not in receipt,'2664 resource stop')
    require(initial['status']=='not_started' and initial['exit_code']is None and initial['failure']is None,'2664 initial request differs')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(receipt[key],initial[key]),'2664 request/receipt mismatch: '+key)
    require(same_json(receipt['command'],gate['expected_argv']) and same_json(outcome['command_argv'],gate['expected_argv']) and receipt['cwd']==str(ROOT),'2664 command identity differs')
    for field,expected in (('policy','receipt_policy'),('inputs','receipt_inputs'),('outputs','receipt_outputs'),('expected_outputs','receipt_expected_outputs'),('evidence_files','raw_evidence_sha256')):
        require(same_json(receipt[field],gate[expected]),'2664 receipt descriptor differs: '+field)
    require(terminal['schema']=='promotion_generation3_preservation_root_observation_v1' and absence['schema']=='promotion_generation3_preservation_terminal_absence_v1','2664 terminal/absence schema differs')
    integer(terminal['session_id'],'2664 diagnosed session',expected=2664);integer(terminal['outer_exit_code'],'2664 diagnosed exit',expected=0)
    require(terminal['whole_generation_preservation_verified']is True and terminal['usable_as_origin']is False and outcome['usable_as_origin']is False,'2664 preservation not an origin')
    require(same_json(terminal['receipt'],gate['receipt_identity']) and same_json(absence['receipt'],gate['receipt_identity']) and outcome['receipt_sha256']==gate['receipt_identity']['sha256']==gate['pins'][gate['receipt']] and str(Path(outcome['attempt'])/'receipt.json')==gate['receipt_identity']['path'],'2664 receipt identity differs')
    for name,digest in receipt['evidence_files'].items():require(gate['pins'][str(Path(gate['receipt']).with_name(name))]==digest,'2664 raw evidence pin differs')
    require(same_json(absence['leader'],receipt['leader']),'2664 last leader differs')
    leaders=gate['leaders'];require(type(leaders)is list and len(leaders)==124,'2664 full124 leaders required');exact_leaders(absence['leaders'],leaders)
    inherited=leader_union(previous['leaders']);current=leader_union(leaders)
    require(all(pid in current and same_json(current[pid],leader)for pid,leader in inherited.items()),'2664 omits/changes a checked historical leader')
    require(receipt['leader']['pid']in current and same_json(current[receipt['leader']['pid']],receipt['leader']),'2664 last receipt group absent')
    validate_absence(absence,leaders,gate['observation_count']);require(same_json(absence['groups'],sorted(row['pgrp']for row in leaders)),'2664 group vector differs')
    integer(absence['launcher_pid'],'2664 launcher pid',positive=True)
    require(absence['launcher_pid']==gate['launcher_pid'] and absence['launcher_pid_absent']is True,'2664 launcher identity differs')
    absent_pids=previous['required_absent_pids']+[absence['launcher_pid']]
    require(all(row['pid']not in absent_pids for row in absence['observations']),'historical launcher observed at2664 boundary')
    times=[timestamp(previous['latest_absence_finished']),timestamp(outcome['started_utc']),timestamp(receipt['started_utc']),timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),prefix_timestamp(collection['recorded_utc']),timestamp(absence['started_utc']),timestamp(absence['finished_utc']),timestamp(terminal['recorded_utc'])]
    require(times==sorted(times),'2664 terminal/absence chronology differs');false_flags(receipt,initial,terminal,absence)
    return {**previous,'preservation2664':{'collection':collection,'outcome':outcome,'root_observation':terminal,'proof_acceptance':False,'usable_as_origin':False},'leaders':leaders,'required_absent_pids':absent_pids,'latest_absence_finished':absence['finished_utc']}


def predecessors(snapshot,plan):
    return preservation_boundary2664(snapshot,plan,historical_predecessors(snapshot,plan))


def verify_recipe(snapshot,plan):
    recipe=snapshot.json(plan['recipe']['path'],plan['recipe']['sha256']);peer=snapshot.json(plan['independent_recipe_review']['path'],plan['independent_recipe_review']['sha256']);review=snapshot.json(plan['root_recipe_review']['path'],plan['root_recipe_review']['sha256']);concrete=snapshot.json(plan['concrete_recipe']['path'],plan['concrete_recipe']['sha256'])
    require(recipe['schema']=='persistent_string_promotion_partial583_launch_candidate_v4','wrong V4 recipe')
    require(review['schema']=='persistent_string_promotion_launch_root_source_review_v4' and review['source_review_passed']is True and review['current_runtime_or_origin_artifacts_reverified_by_this_review']is False,'wrong root V4 source review')
    require(peer['schema']=='persistent_string_promotion694_v4_independent_launch_recipe_review_v1' and peer['source_review_pass']is True and peer['candidate_sha256']==plan['recipe']['sha256'],'wrong peer V4 source review')
    for record in (recipe,peer,review,concrete):require(record['execution_authorization']is False,'source recipe claims authorization')
    require(recipe['actual_job_started']is False and recipe['proof_tools_executed']is False and peer['actual_origin_artifact_or_archive_replay']is False and peer['outer_launcher_approved']is False,'source record claims actual/outer clearance')
    integer(peer['actual_jobs_launched'],'peer actual jobs',expected=0);false_flags(recipe,peer,review,concrete)
    integer(review['checked_inputs'],'root current inputs',expected=986);require(len(review['checked_files'])==986,'wrong root current map')
    for path,digest in review['checked_files'].items():
        p=Path(path);snapshot.file(p if p.is_absolute()else ROOT/p,digest)
    for key in ('all_resources_and_original_verifier_unchanged','exact694_modules6675_edges','known_failed_generations_not_reused','original583_only_577_reuse117_fresh','separate_outer_source_review_and_latest_root_gate_required','source_recipe_not_actual_compilation_or_kernel_acceptance'):
        require(review[key]is True,'root V4 scope differs: '+key)
    request=recipe['outer_request_expected'];require(same_json(recipe['command_argv'],plan['command_argv']) and recipe['cwd']==str(ROOT),'V4 literal producer argv differs')
    require(request['build']==str(BUILD) and recipe['driver_sha256']==plan['driver_sha256'],'V4 build/driver differs')
    encoded=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();digest=hashlib.sha256(encoded).hexdigest()
    require(digest==recipe['outer_request_expected_sha256']==review['expected_request_sha256']==peer['expected_request_sha256']==plan['expected_request_sha256'],'V4 exact request differs')
    require(same_json(request['resource_contract'],plan['resource_contract']) and same_json(recipe['resource_contract'],plan['resource_contract']),'V4 resource contract differs')
    require(request['partial_result_sha256']==recipe['partial_certificate_sha256']==plan['partial_certificate_sha256'],'original583 origin differs')
    snapshot.file(request['partial_result'],plan['partial_certificate_sha256']);snapshot.file(recipe['command_argv'][1],plan['driver_sha256']);snapshot.file(request['plan'],recipe['plan_sha256']);snapshot.file(request['source_pins'],recipe['source_pins_sha256'])
    for record,key in ((recipe,'source_modules'),(peer,'module_count')):integer(record[key],'module count',expected=694)
    for record in (recipe,peer):integer(record['import_edges'],'import edges',expected=6675)
    integer(recipe['expected_reuse'],'original reuse',expected=577);integer(recipe['expected_compile'],'fresh compiles',expected=117);integer(peer['expected_original_reuse'],'peer original reuse',expected=577);integer(peer['expected_fresh_compile'],'peer fresh compiles',expected=117)
    require(concrete['schema']=='persistent_string_promotion_v4_inert_recipe_v1' and concrete['ready']is False and concrete['serial_slot_assigned']is False and concrete['outer_launcher_created']is False and concrete['fresh_paths_inspected_or_created']is False,'concrete recipe scope differs')
    require(same_json(concrete['producer_argv'],plan['command_argv']) and concrete['cwd']==str(ROOT) and concrete['fresh_build']==str(BUILD) and concrete['proposed_outer_log']==str(LOG),'concrete recipe argv/path differs')
    require(same_json(concrete['producer'],{'path':recipe['command_argv'][1],'sha256':plan['driver_sha256']}) and same_json(concrete['plan'],{'path':request['plan'],'sha256':recipe['plan_sha256']}) and same_json(concrete['pins'],{'path':request['source_pins'],'sha256':recipe['source_pins_sha256']}),'concrete producer/control descriptors differ')
    require(same_json(concrete['expected_request'],{'path':str(ROOT/recipe['outer_request_expected_file']),'sha256':digest}) and same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and same_json(concrete['python_historical_identity'],recipe['python']),'concrete request/environment identity differs')
    require(same_json(snapshot.json(concrete['expected_request']['path'],digest),request),'expected request bytes decode differently')
    return recipe


def precommand_refusal(snapshot,descriptor_value,job):
    diagnosis=descriptor(snapshot,descriptor_value)
    fields={'schema','issuer','session_id','outer_collection','outer_outcome','launcher_pid','actual_commands_started','actual_command_receipts','child_group_identity','precommand_refusal','proof_acceptance','full_port_complete'}
    require(type(diagnosis)is dict and set(diagnosis)==fields and diagnosis['schema']=='persistent_string_promotion_root_precommand_refusal_v1' and diagnosis['issuer']=='root','explicit root precommand diagnosis required')
    integer(diagnosis['session_id'],'refusal session',expected=job['session_id']);integer(diagnosis['launcher_pid'],'refusal launcher',expected=job['launcher_pid']);integer(diagnosis['actual_commands_started'],'refusal commands',expected=0)
    require(same_json(diagnosis['outer_collection'],job['collection']) and same_json(diagnosis['outer_outcome'],job['outcome']),'refusal does not bind exact collected terminal')
    require(same_json(diagnosis['actual_command_receipts'],[]) and diagnosis['child_group_identity']is None and diagnosis['precommand_refusal']is True,'refusal invents/omits a started command')
    false_flags(diagnosis);return diagnosis



def preflight(snapshot, linux_job, gate_path, gate_sha):
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    snapshot.file(__file__);recipe=verify_recipe(snapshot,plan)
    python=recipe['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(recipe['command_argv'][0]=='python3' and shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'selected Python identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(not any(env.get(key) for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM')),'unsupported Python/proof runtime override')
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan);gate=root_scheduling_gate(snapshot,plan,gate_path,gate_sha,previous)
    memory=linux_job.memory_sample();require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=11*1024**3,'actual headroom below11GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)};require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,LOG))
    for parent in (BUILD.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    bindings=snapshot.finish()
    scan=scan_groups(gate['leaders'])
    if any(row['pid'] in gate['required_absent_pids'] for row in scan['observations']):
        error=ValueError('prior launcher PID present in final live scan');error.scan_report=scan;raise error
    return plan,env,{'schema':'persistent_string_promotion_actual_launch_preflight_v4','recorded_utc':utc(),'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':gate,'prior_group_scan':scan,'source_modules':694,'expected_reuse':577,'expected_fresh':117,'memory':memory,'minimum_headroom_bytes':11*1024**3,'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,'command_argv':plan['command_argv'],'expected_request_sha256':plan['expected_request_sha256'],'original_live_origin_chain_delegated_to_frozen_producer':True,'proof_acceptance':False,'full_port_complete':False,'scope':'One-shot root scheduling only; collected preparation or audit does not confer proof or reusable-origin acceptance.'}


def main():
    optimization_guard()
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--root-scheduling-gate',required=True);parser.add_argument('--root-scheduling-gate-sha256',required=True);args=parser.parse_args()
    snapshot_module,linux_job=load_helpers()
    global strict_json_loads,same_json
    strict_json_loads,same_json=snapshot_module.strict_json_loads,snapshot_module.same_json
    fresh((BUILD,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'persistent_string_promotion_outer_start_v4','recorded_utc':utc(),'launcher_pid':os.getpid(),'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False})
    started=utc();plan=None;child_exit=None
    try:
        plan,env,record=preflight(snapshot_module.Snapshot(),linux_job,args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,LOG))
        with LOG.open('x') as stream:
            child_exit=subprocess.call(plan['command_argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env);stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');outer_exit=child_exit;status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'persistent_string_promotion_outer_failure_v4','recorded_utc':utc(),'exception':traceback.format_exc(),'failed_group_scan':getattr(error,'scan_report',None),'producer_exit_code':child_exit,'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'persistent_string_promotion_actual_outer_outcome_v4','started_utc':started,'finished_utc':utc(),'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),'command_argv':None if plan is None else plan['command_argv'],'expected_request_sha256':None if plan is None else plan['expected_request_sha256'],'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)



"""Shared pure accounting predicate; Snapshot retains all physical observations."""
V9_PYTHON_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
V9_PYTHON_CANONICAL='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
V9_PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'

def v9_validate_observed_input_closure(snapshot, canonical_gate, input_refs):
    """Account for the one historical alias without rewriting observed or input maps.

    Actual callers supply the real Snapshot: bind/paths and later finish retain
    lexical, target, ancestor and file identity checks. A retained pure caller
    models those labels only and makes no physical identity observation claim.
    """
    require(type(snapshot.files) is dict and type(input_refs) is dict,'complete observed and input maps')
    observed=dict(snapshot.files)
    for path,digest in observed.items():
        require(type(path) is str and Path(path).is_absolute() and str(Path(path))==path
                and '..' not in Path(path).parts,'canonical observed input spelling')
        if path==str(canonical_gate):
            continue  # Existing gate-file exception; the gate must not hash itself.
        lexical,resolved=snapshot.bind(path)
        require(str(lexical)==path,'observed lexical binding changed')
        accounted=path
        if path==V9_PYTHON_ALIAS:
            require(str(resolved)==V9_PYTHON_CANONICAL and digest==V9_PYTHON_SHA
                    and observed.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and input_refs.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and V9_PYTHON_ALIAS not in input_refs,'fixed Python alias target/hash/canonical pin')
            accounted=V9_PYTHON_CANONICAL
        else:
            require(str(resolved)==path,'unrecognized observed input alias')
        require(input_refs.get(accounted)==digest,
                'V9 finite map omits preimport, source, recipe or replayed historical input: '+path)


# Additive fragment after every unchanged V6 definition and before the V7 footer.
V7_PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v9.json'
V7_PLAN_SHA = '831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a'


def v7_checked_frame(gate_path, gate_sha):
    frame=globals().get('_V7_CHECKED_FRAME')
    require(type(frame) is dict and set(frame)=={'gate_path','gate_sha256','modules','bound','source_refs'},
            'V7 requires the reviewed exact-buffer guard handoff')
    require(frame['gate_path']==gate_path and frame['gate_sha256']==gate_sha,'V7 handoff gate differs')
    require(type(frame['modules']) is dict and set(frame['modules'])=={'recovery','post','peer','capture'},'complete V7 checked module set')
    return frame


def preflight_v7(snapshot,linux_job,gate_path,gate_sha):
    frame=v7_checked_frame(gate_path,gate_sha)
    v7plan=snapshot.json(V7_PLAN,V7_PLAN_SHA)
    require(v7plan['schema']=='persistent_string_promotion_recovery_source_plan_v9' and
            same_json(v7plan['base_plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'V7 source plan/base binding')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        require(v7plan[key] is False,'source plan cannot grant actual authority')
    require(v7plan['ready'] is False and all(value is None for value in v7plan['actual_anchors'].values()),'source plan actual anchors must remain null')
    source_memory=linux_job.memory_sample()
    require(type(source_memory['effective_headroom_bytes']) is int and source_memory['effective_headroom_bytes']>=11*1024**3,
            'actual headroom below11GiB before finite recovery rereads')
    # Include the complete preimport guard closure in the final Snapshot.finish.
    for path,(digest,_) in frame['bound'].inputs.items():snapshot.file(path,digest)
    for path,digest in v7plan['source_inputs'].items():snapshot.file(path,digest)
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    snapshot.file(__file__);recipe=verify_recipe(snapshot,plan)
    python=recipe['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(recipe['command_argv'][0]=='python3' and shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'selected Python identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(not any(env.get(key) for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM')),'unsupported Python/proof runtime override')
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan)
    canonical=canonical_gate_path(snapshot,gate_path);gate=snapshot.json(canonical,gate_sha)
    expected={'plan':{'path':str(V7_PLAN),'sha256':V7_PLAN_SHA},'guard':frame['source_refs']['guard'],
              'launcher':frame['source_refs']['outer']}
    for key,value in expected.items():require(same_json(gate[key],value),'V7 selected code differs: '+key)
    require(gate['launcher']['path']==str(Path(__file__).absolute()),'V7 running outer path differs')
    require(type(gate['input_refs']) is dict,'complete explicit V7 input map')
    v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])
    result=frame['modules']['recovery']['validate'](snapshot,frame['bound'],gate,{'path':str(canonical),'sha256':gate_sha},
                                                   v7plan,plan,previous,globals(),frame['modules'])
    memory=linux_job.memory_sample();require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=11*1024**3,'actual headroom below11GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)};require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,LOG))
    for parent in (BUILD.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    age=(timestamp(utc())-timestamp(gate['issued_utc'])).total_seconds()
    require(0<=age<=120,'V7 root one-shot gate is future-dated or older than120seconds')
    frame['bound'].finish()
    bindings=snapshot.finish()
    scan=scan_groups(result['leaders'])
    if any(row['pid'] in result['required_absent_pids'] for row in scan['observations']):
        error=ValueError('prior launcher PID present in final live scan');error.scan_report=scan;raise error
    return plan,env,{'schema':'persistent_string_promotion_recovery_launch_preflight_v7','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':result,
        'prior_group_scan':scan,'source_modules':694,'expected_reuse':577,'expected_fresh':117,
        'source_admission_memory':source_memory,'memory':memory,'minimum_headroom_bytes':11*1024**3,
        'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,'command_argv':plan['command_argv'],
        'expected_request_sha256':plan['expected_request_sha256'],'original_live_origin_chain_delegated_to_frozen_producer':True,
        'proof_acceptance':False,'full_port_complete':False,
        'scope':'Dedicated root recovery scheduling only; original42729 terminal remains lost; audit/capture/peer disposition grants no proof or reusable-origin acceptance.'}


def main_v7():
    optimization_guard()
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--root-scheduling-gate',required=True);parser.add_argument('--root-scheduling-gate-sha256',required=True);args=parser.parse_args()
    v7_checked_frame(args.root_scheduling_gate,args.root_scheduling_gate_sha256)
    snapshot_module,linux_job=load_helpers()
    global strict_json_loads,same_json
    strict_json_loads,same_json=snapshot_module.strict_json_loads,snapshot_module.same_json
    fresh((BUILD,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'persistent_string_promotion_recovery_outer_start_v7','recorded_utc':utc(),
         'launcher_pid':os.getpid(),'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,
         'proof_acceptance':False,'full_port_complete':False})
    started=utc();plan=None;child_exit=None
    try:
        plan,env,record=preflight_v7(snapshot_module.Snapshot(),linux_job,args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,LOG))
        with LOG.open('x') as stream:
            child_exit=subprocess.call(plan['command_argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env);stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');outer_exit=child_exit;status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'persistent_string_promotion_recovery_outer_failure_v7','recorded_utc':utc(),
             'exception':traceback.format_exc(),'failed_group_scan':getattr(error,'scan_report',None),
             'producer_exit_code':child_exit,'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'persistent_string_promotion_recovery_outer_outcome_v7','started_utc':started,'finished_utc':utc(),
        'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),
        'command_argv':None if plan is None else plan['command_argv'],
        'expected_request_sha256':None if plan is None else plan['expected_request_sha256'],
        'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)


if __name__=='__main__':main_v7()
