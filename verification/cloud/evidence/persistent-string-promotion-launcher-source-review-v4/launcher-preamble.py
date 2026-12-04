"""Separate 694 V2 outer launcher V4; scheduling after three exact failures only."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import traceback

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v4.json'
PLAN_SHA = 'PENDING_PLAN_HASH'
OUT = CLOUD / 'evidence/persistent-string-promotion-actual-launch-v2'
BUILD = Path('/workspace/.proof-native/linux-persistent-string-promotion-v2')
LOG = Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v2.log')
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
