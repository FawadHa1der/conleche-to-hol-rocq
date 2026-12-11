"""Root-authorized final absence collection; no command or proof dispatch."""
import ast
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import traceback

ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
SELF=E/'persistent-string-promotion-final-absence-source-v7/collector.py'
OUT=E/'persistent-string-promotion-final-absence-v8'
ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v8.json'
ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v7.json'
PREPARED=E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json'
HISTORY=E/'persistent-string-promotion-boundary-bindings-v10/post-disposition-history.json'
OUTER=E/'hol-remaining100-success-portable-outer-source-v2/launcher.py'
OUTER_SHA='cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'
RECOVERY=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py'
RECOVERY_SHA='424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685'
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py'
LEGACY_SHA='15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'
SOURCE_PINS={str(OUTER):OUTER_SHA,str(RECOVERY):RECOVERY_SHA,str(LEGACY):LEGACY_SHA,
 str(E/'hol-remaining100-success-portable-source-v2/worker.py'):'7168d6004360732d37a0f91d2bc3fab5d7e97e53816bb30b88aef0118d5ecab2',
 str(E/'guard-hol-remaining100-completed-audit-v3.py'):'78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 str(C/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
ABSENCE_SCHEMA='persistent_string_promotion_root_one_shot_absence_v7'
PREPARATION_FIELDS='schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'
ACTIVATION_FIELDS='schema issuer issued_utc source root_source_review prepared_result actual_preparation_accepted no_intervening_command_jobs proof_acceptance full_port_complete'

def need(value,message):
    if not value:raise ValueError(message)

def encode(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()

def reference(path,digest):return {'path':str(path),'sha256':digest}

def timestamp():return datetime.datetime.now(datetime.timezone.utc)

def save(name,value):
    raw=encode(value);p=OUT/name
    with p.open('xb')as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
    return reference(p,hashlib.sha256(raw).hexdigest())

def load_sources():
    # Authenticate before compiling even the canonical-reader bootstrap.
    raw=OUTER.read_bytes();need(hashlib.sha256(raw).hexdigest()==OUTER_SHA,'outer bootstrap hash')
    scope={'Path':Path,'os':os,'stat':stat,'hashlib':hashlib,'re':re}
    tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in ('require','checked')]
    need(len(nodes)==2,'fixed checked bootstrap definitions')
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(OUTER),'exec',dont_inherit=True,optimize=0),scope)
    checked=scope['checked'];raw=checked(OUTER,OUTER_SHA)
    outer={'__name__':'_checked_absence_outer','__file__':str(OUTER)}
    exec(compile(raw,str(OUTER),'exec',dont_inherit=True,optimize=0),outer)
    h=outer['helpers']()  # Loads pinned source definitions; does not call memory_sample.
    recovery={'__name__':'_checked_absence_recovery','__file__':str(RECOVERY)}
    exec(compile(checked(RECOVERY,RECOVERY_SHA),str(RECOVERY),'exec',dont_inherit=True,optimize=0),recovery)
    legacy={'re':re,'datetime':datetime,'same_json':recovery['same']}
    names=('require','integer','timestamp','parse_proc_stat','validate_leader','leader_union','exact_leaders','validate_absence','false_flags')
    outer['selected'](checked(LEGACY,LEGACY_SHA),LEGACY,names,legacy)
    return outer,h,recovery,legacy

def validate_prepared(value,h,recovery,legacy):
    recovery['exact'](value,PREPARATION_FIELDS,'root-accepted preparation result')
    need(value['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','preparation schema')
    for key in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        need(value[key]is False,'preparation authority '+key)
    need(recovery['same'](value['post_disposition_sessions'],[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]),'complete accepted archive/decoder session list')
    leaders=value['leaders'];pids=value['required_absent_pids']
    need(type(leaders)is list and len(leaders)==704,'complete prepared leader vector')
    legacy['exact_leaders'](leaders,leaders)
    need(len({x['pgrp']for x in leaders})==len(leaders),'canonical unique prepared groups')
    need(type(pids)is list and len(pids)==68 and all(type(p)is int and p>0 for p in pids)
         and pids==sorted(set(pids)),'complete prepared control PID vector')
    recovery['utc'](value['latest_history_utc'])
    history_ref=recovery['ref'](value['history_ref']);need(history_ref['path']==str(HISTORY),'fixed prepared history path')
    need(type(value['history'])is dict and type(value['complete_input_refs'])is dict,'prepared history and finite pin map')
    history_raw=(json.dumps(value['history'],indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    need(hashlib.sha256(history_raw).hexdigest()==history_ref['sha256']
         and value['complete_input_refs'].get(str(HISTORY))==history_ref['sha256'],'prepared history bytes and pin agree')
    for p,d in value['complete_input_refs'].items():recovery['ref'](reference(p,d))
    return leaders,pids

def validate_activation(value,source_sha,checked,parser,recovery,now):
    recovery['exact'](value,ACTIVATION_FIELDS,'root absence activation')
    need(value['schema']=='persistent_string_promotion_final_absence_root_disposition_v1'
         and value['issuer']=='root','root absence activation schema')
    need(value['actual_preparation_accepted']is True and value['no_intervening_command_jobs']is True,'root actual preparation and serial history assertions')
    recovery['flags'](value)
    need(0<=(now-recovery['utc'](value['issued_utc'])).total_seconds()<=120,'fresh root absence activation')
    need(recovery['same'](value['source'],reference(SELF,source_sha)),'exact collector source')
    review_ref=recovery['ref'](value['root_source_review']);prepared_ref=recovery['ref'](value['prepared_result'])
    need(review_ref['path']==str(ROOT_REVIEW)and prepared_ref['path']==str(PREPARED),'fixed review and preparation paths')
    review=parser(checked(Path(review_ref['path']),review_ref['sha256']))
    need(review['source_review_passed']is True and recovery['same'](review['blocking_findings'],[]),'root source review clear')
    recovery['flags'](review)
    required={str(SELF):source_sha,**SOURCE_PINS}
    need(type(review['checked_files'])is dict and all(review['checked_files'].get(p)==d for p,d in required.items()),'root review complete source pins')
    return prepared_ref

def scan_and_validate(prepared,h,recovery,legacy,record_raw,now):
    leaders,pids=validate_prepared(prepared,h,recovery,legacy)
    try:raw=h['scan_groups'](leaders)
    except h['GroupScanRefusal']as error:
        record_raw(error.report)
        raise
    record_raw(raw)  # Preserve the unmodified raw report before any further rejection.
    recovery['exact'](raw,'started_utc finished_utc groups observations members errors disappeared','raw guard scan')
    need(type(raw['observations'])is list,'raw observation vector')
    for row in raw['observations']:
        need(type(row)is dict and set(row)=={'pid','pgrp','start_ticks','state','raw_stat'},'strict guard raw row shape')
        parsed=h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat'])
        need(recovery['same'](parsed,row),'strict guard raw row reparse differs')
        need(row['pid']not in pids,'known control PID remains')
    projection={**raw,'schema':ABSENCE_SCHEMA,'issuer':'root','leaders':leaders,'required_absent_pids':pids,
                'proof_acceptance':False,'full_port_complete':False}
    recovery['validate_absence'](projection,leaders,pids,recovery['utc'](prepared['latest_history_utc']),now(),legacy,ABSENCE_SCHEMA)
    return projection

def main():
    started=timestamp().isoformat();created=False;raw_state={'available':False,'report':None};files={}
    outcome={'schema':'persistent_string_promotion_final_absence_collector_outcome_v1','issuer':'root',
      'started_utc':started,'finished_utc':None,'source':None,'root_activation':None,'prepared_result':None,
      'status':'failed','raw_scan_available':False,'raw_scan':None,'files':files,'absence_validated':False,
      'actual_preparation_revalidated':False,'command_child_spawned':False,'compiler_launch_authorized':False,
      'proof_acceptance':False,'full_port_complete':False,'error':None,'traceback':None}
    code=1
    try:
        need(len(sys.argv)==3,'source SHA and root activation SHA required')
        source_sha,activation_sha=sys.argv[1:]
        outer,h,recovery,legacy=load_sources();checked=outer['checked'];parser=h['strict_json']
        checked(SELF,source_sha);outcome['source']=reference(SELF,source_sha)
        activation_raw=checked(ACTIVATION,activation_sha);activation=parser(activation_raw)
        outcome['root_activation']=reference(ACTIVATION,activation_sha)
        prepared_ref=validate_activation(activation,source_sha,checked,parser,recovery,timestamp())
        prepared_raw=checked(PREPARED,prepared_ref['sha256']);prepared=parser(prepared_raw)
        validate_prepared(prepared,h,recovery,legacy);outcome['prepared_result']=prepared_ref
        # Exclusive directory is the one-shot boundary. No existing path is reused.
        OUT.mkdir(exist_ok=False);created=True
        need(checked(ACTIVATION,activation_sha)==activation_raw and checked(PREPARED,prepared_ref['sha256'])==prepared_raw,'admission bytes changed')
        validate_activation(activation,source_sha,checked,parser,recovery,timestamp())
        def record_raw(report):
            raw_state.update(available=True,report=report)
            files['raw_scan']=save('raw-scan.json',report)
        projection=scan_and_validate(prepared,h,recovery,legacy,record_raw,timestamp)
        files['absence']=save('root-one-shot-absence.json',projection)
        outcome.update(status='absence_validated_not_proof_accepted',absence_validated=True);code=0
    except BaseException as error:
        outcome.update(error={'type':type(error).__name__,'message':str(error)},traceback=traceback.format_exc())
    outcome.update(finished_utc=timestamp().isoformat(),raw_scan_available=raw_state['available'],raw_scan=raw_state['report'])
    if created:
        try:save('outcome.json',outcome)
        except BaseException as error:
            outcome.update(status='failed',absence_validated=False,error={'type':type(error).__name__,'message':str(error)},traceback=traceback.format_exc());code=1
    print(encode(outcome).decode(),end='');return code

if __name__=='__main__':raise SystemExit(main())
