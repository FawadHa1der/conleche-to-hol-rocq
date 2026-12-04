"""Conditional root launch of frozen HOL100 recipe, launcher V3; no execution on import."""
import os
import sys


def optimization_guard(flags=None, environment=None):
    flags = sys.flags if flags is None else flags
    environment = os.environ if environment is None else environment
    if flags.optimize != 0 or environment.get('PYTHONOPTIMIZE'):
        raise RuntimeError('Python optimization is forbidden for launcher and proof driver')


optimization_guard()

import datetime
import json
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

PLAN = CLOUD / 'remaining100-outer-launch-candidate-v3.json'
PLAN_SHA = 'dbe1e09eae442f9f503ea659e2f4886942dc078d1e6e94ba78ab0632af8ef0fc'
OUT = CLOUD / 'evidence/hol-remaining100-actual-launch-v3'
BUILD = Path('/workspace/.proof-native/hol-linux-remaining100-v2')
EVIDENCE = Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v2')
LOG = Path('/workspace/.proof-native/cloud-bootstrap/hol-remaining100-v2.log')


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


def collected(snapshot, gate):
    """A persisted stdout record alone never establishes collected success."""
    collection = snapshot.json(gate['collection_path'])
    outcome = snapshot.json(gate['outcome_path'])
    require(collection['schema'] == gate['collection_schema'], 'wrong collection schema')
    session = integer(collection['session_id'], 'outer session', positive=True)
    require(gate['expected_session_id'] is None or session == gate['expected_session_id'], 'wrong collected outer session')
    returned = collection['tool_result']
    integer(returned['exit_code'], 'collected tool exit', expected=0)
    require(type(returned['chunk_id']) is str and returned['chunk_id'], 'missing terminal tool chunk')
    require(type(returned['output']) is str, 'missing actual collected stdout')
    wall = returned['wall_time_seconds']
    require(type(wall) in (int,float) and 0 <= wall < float('inf'), 'invalid collection wall time')
    require(same_json(strict_json_loads(returned['output']), outcome), 'collected output differs from terminal outcome')
    require(outcome['schema'] == gate['outcome_schema'] and outcome['command_argv'] == gate['argv'] and
            outcome['outer_log'] == gate['outer_log'], 'terminal outcome identity differs')
    integer(outcome['outer_exit_code'], 'outer exit', expected=0)
    for record in (collection,outcome):
        require(record['proof_acceptance'] is False and record['full_port_complete'] is False, 'terminal scheduling record claims proof acceptance')
    require(timestamp(outcome['started_utc']) <= timestamp(outcome['finished_utc']) <= timestamp(collection['recorded_utc']), 'invalid outer chronology')
    snapshot.file(gate['outer_log'])
    return collection, outcome


def terminal_receipt(snapshot, path, command, cwd, expected_sha=None):
    receipt = snapshot.json(path, expected_sha)
    integer(receipt['schema'], 'runner schema', expected=1)
    integer(receipt['exit_code'], 'runner exit', expected=0)
    require(receipt['status']=='command_passed_not_proof_accepted' and receipt['failure'] is None, 'prior command did not finish successfully')
    require(receipt['command']==command and receipt['cwd']==str(cwd) and receipt['runner_sha256']==contract.RUNNER_SHA, 'prior runner command identity differs')
    require(receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False, 'runner claims proof acceptance')
    request_path = Path(path).with_name('request.json')
    request = snapshot.json(request_path, receipt['evidence_files']['request.json'])
    integer(request['schema'], 'request schema', expected=1)
    require(request['status']=='not_started' and request['exit_code'] is None and request['failure'] is None, 'wrong original command request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','proof_acceptance','full_port_complete'):
        require(same_json(request[key],receipt[key]), 'prior request/receipt mismatch: '+key)
    leader = receipt['leader']
    for key in ('pid','pgrp','start_ticks'):integer(leader[key], 'leader '+key, positive=True)
    require(leader['pid']==leader['pgrp'], 'prior worker group leader differs')
    return receipt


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
    require(receipt['command']==gate['worker_argv'] and receipt['cwd']==str(ROOT) and receipt['runner_sha256']==contract.RUNNER_SHA,'native runner identity differs')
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
    require(absence['members']==[] and absence['errors']==[] and absence['disappeared']==[] and len(absence['observations'])==165,'native recorded group absence incomplete')
    require(all(row['pgrp']!=leader['pgrp'] for row in absence['observations']),'native recorded member hidden')
    times=[phase['finished_utc'],receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']]
    times=[timestamp(value) for value in times]
    require(times==sorted(times),'native terminal/absence chronology differs')
    for row in (collection,outcome,receipt,request,phase,diagnosis,absence):
        require(row['proof_acceptance'] is False and row['full_port_complete'] is False,'native scheduling record claims acceptance')
    snapshot.file(gate['outer_log'])
    return collection,outcome,receipt


def predecessors(snapshot, plan):
    native = plan['predecessors']['native']
    promotion = plan['predecessors']['promotion694']
    nc, no, nr = failed_native(snapshot,native)
    pc, po = collected(snapshot,promotion)
    require(timestamp(no['finished_utc']) <= timestamp(po['started_utc']), '694 outcome predates native completion')
    native_inputs={}
    for path,digest in native['command_inputs_sha256'].items():
        snapshot.file(path,digest); _,canonical=snapshot.bind(path);native_inputs[str(canonical)]=digest
    require(nr['inputs']==native_inputs, 'native receipt is not the planned build worker')
    require(same_json(nr['policy'],native['runner_policy']), 'wrong previous native resource identity')
    request = snapshot.json(promotion['request_path'],promotion['expected_request_sha256'])
    require(same_json(request,promotion['expected_request']), '694 request differs from its frozen plan')
    require(po['expected_request_sha256']==promotion['expected_request_sha256'], '694 outcome/request binding differs')
    result = snapshot.json(promotion['result_path'])
    require(result['schema']=='rocq_partial_extension_result_v3' and result['status']=='partial_origin_extension_recursive_kernel_check_passed' and
            result['driver_sha256']==promotion['driver_sha256'] and 'exception' not in result, '694 generation is not terminal successful')
    for key,expected in (('source_modules',694),('reused_modules',577),('compiled_modules',117)):
        integer(result[key], '694 '+key, expected=expected)
    require(result['proof_acceptance'] is False and result['full_port_complete'] is False and result['recursive_kernel_checked'] is True,
            'wrong 694 terminal scope')
    last = result['commands'][-1]
    require(last['label']=='recursive_kernel' and same_json(result['kernel_receipt'],{k:v for k,v in last.items() if k!='label'}),
            '694 last command/kernel binding differs')
    path = Path(last['receipt'])
    require(path.name=='receipt.json' and path.parent.parent==Path(promotion['build'])/'evidence', '694 kernel receipt outside exact generation')
    pr = terminal_receipt(snapshot,path,promotion['kernel_argv'],Path(promotion['build']),last['receipt_sha256'])
    require(pr['inputs'].get(promotion['request_path'])==promotion['expected_request_sha256'], '694 kernel did not bind its original request')
    require(pr['expected_outputs']==[] and pr['outputs']=={}, 'unexpected 694 kernel outputs')
    return {'native':{'collection':nc,'outcome':no,'receipt_path':native['receipt_path'],'leader':nr['leader'],
                     'status':'failed_on_upstream_admitted_declarations','proof_acceptance':False,
                     'scope':'Scheduling after exact failure; no native acceptance or retry.'},
            'promotion694':{'collection':pc,'outcome':po,'receipt_path':str(path),'leader':pr['leader']}}


def scan_groups(leaders, proc=Path('/proc')):
    groups = {integer(leader['pgrp'],'prior process group',positive=True) for leader in leaders}
    report = {'started_utc':utc(),'groups':sorted(groups),'observations':[],'members':[],'errors':[],'disappeared':[]}
    for path in proc.iterdir():
        if not path.name.isdigit():continue
        try:
            raw = (path/'stat').read_text(); fields = raw[raw.rindex(')')+2:].split()
            row = {'pid':int(path.name),'pgrp':int(fields[2]),'start_ticks':int(fields[19]),'state':fields[0],'raw_stat':raw}
            report['observations'].append(row)
            if row['pgrp'] in groups:report['members'].append(row)
        except (FileNotFoundError,ProcessLookupError):report['disappeared'].append(int(path.name))
        except Exception as error:report['errors'].append({'pid':int(path.name),'error':str(error)})
    report['finished_utc']=utc()
    require(not report['members'] and not report['errors'], 'prior process group present or incomplete process observation')
    return report


def preflight(snapshot):
    plan = snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    review = snapshot.json(plan['root_review']['path'],plan['root_review']['sha256'])
    require(review['source_review_passed'] is True and review['resource_proposal_approved'] is True and
            review['actual_execution_authorized'] is False and review['full_port_complete'] is False,'wrong root source/resource disposition')
    for path,digest in review['checked_inputs'].items():snapshot.file(path,digest)
    snapshot.file(__file__)
    producer_plan = snapshot.json(CLOUD/'remaining100-linux-plan-v2.json',plan['producer_plan_sha256'])
    require(producer_plan['launch_argv']==plan['argv'] and producer_plan['build_dir']==str(BUILD) and
            producer_plan['evidence_dir']==str(EVIDENCE),'changed exact producer launch request')
    for path,digest in producer_plan['source_and_helper_pins'].items():snapshot.file(path,digest)
    data = contract.load_contract(snapshot)
    for source in data['sources']:snapshot.file(source['source'],source['source_sha256'])
    contract.check_tool_identities(snapshot,data)
    observations = snapshot.json(CLOUD/'evidence/hol-remaining100-source-v1/interpreter-chain.json',plan['interpreter_observation_sha256'])
    for row in observations['selected_executables']:
        if 'shebang' in row:
            content=snapshot.read(row['supplied_path'],row['sha256'])
            require(content.split(b'\n',1)[0].decode('ascii')==row['shebang'],'selected bytecode interpreter changed')
    python = plan['python']
    env = dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and
            str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'Python interpreter identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous = predecessors(snapshot,plan)
    groups = scan_groups([row['leader']for row in previous.values()])
    memory = linux_job.memory_sample()
    require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=8*1024**3,'actual headroom below8GiB')
    disks = {str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)}
    require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,EVIDENCE,LOG))
    for parent in (BUILD.parent,EVIDENCE.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    bindings = snapshot.finish()
    return plan,env,{'schema':'hol_remaining100_actual_launch_preflight_v3','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'prior_group_scan':groups,
        'memory':memory,'minimum_headroom_bytes':8*1024**3,'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,
        'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],
        'source_modules':100,'exact_exports':516,'prospective_math_prefix':342,
        'proof_acceptance':False,'full_port_complete':False,
        'scope':'Scheduling admission only; predecessor proof/correspondence acceptance and new completed audit remain separate.'}


def main():
    optimization_guard()
    fresh((BUILD,EVIDENCE,LOG,OUT))
    OUT.mkdir()
    save('launch-start.json',{'schema':'hol_remaining100_outer_start_v3','recorded_utc':utc(),
        'launcher_pid':os.getpid(),'proof_acceptance':False,'full_port_complete':False})
    started=utc(); child_exit=None; plan=None
    try:
        plan,env,record=preflight(Snapshot())
        save('preflight.json',record)
        fresh((BUILD,EVIDENCE,LOG))
        with LOG.open('x')as stream:
            child_exit=subprocess.call(plan['argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env)
            stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit')
        status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
        outer_exit=child_exit
    except BaseException:
        status='launcher_refused_or_failed'
        outer_exit=1
        save('launch-failure.json',{'schema':'hol_remaining100_outer_failure_v3','recorded_utc':utc(),
            'exception':traceback.format_exc(),'producer_exit_code':child_exit,
            'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'hol_remaining100_actual_outer_outcome_v3','started_utc':started,'finished_utc':utc(),
        'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),
        'command_argv':None if plan is None else plan['argv'],
        'producer_plan_sha256':'d0d6e83a47c761ca4a45a6f505fdf665643a3870c4a0b1a56f47788dafe3ffd1',
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal)
    print(json.dumps(terminal,allow_nan=False),flush=True)
    raise SystemExit(outer_exit)


if __name__=='__main__':main()
