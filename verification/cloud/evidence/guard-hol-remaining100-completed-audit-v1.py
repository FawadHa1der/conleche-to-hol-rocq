"""Frozen source-only candidate: exact-buffer invocation of unchanged HOL100 auditor.

Main is for a future root-assigned completed-audit slot. This file is not a
producer, proof compiler, runtime replay, resource runner or gate issuer.
"""
import argparse
import datetime
import hashlib
import os
from pathlib import Path
import re
import stat
import sys
import types

ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/hol-linux-remaining100-v3')
EVIDENCE=Path('/workspace/.proof-native/hol-linux-remaining100-evidence-v3')
OUT=CLOUD/'evidence/hol-remaining100-completed-audit-actual-v1'
REPORT=OUT/'completed-audit.json'
RECIPE=CLOUD/'hol-remaining100-completed-audit-launch-recipe-v1.json'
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
        module=types.ModuleType(name);module.__file__=str(CLOUD/(name+'.py'));module.__package__=''
        sys.modules[name]=module
        exec(compile(buffers[name],module.__file__,'exec',dont_inherit=True,optimize=0),module.__dict__)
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

def validate_activation(snapshot,activation,same_json,strict_json_loads,now):
    fields={'schema','issuer','one_shot','serial_slot_assigned','all_jobs_since_producer_activation_listed','issued_utc','recipe','guard','root_source_review','producer_plan','baseline_activation','producer_result','producer_ledger','completed_jobs','fresh_absence','resource_policy','report','proof_acceptance','full_port_complete'}
    require(type(activation)is dict and set(activation)==fields,'activation fields')
    require(activation['schema']=='hol_remaining100_completed_audit_root_activation_v1'and activation['issuer']=='root','root activation required')
    for key in ('one_shot','serial_slot_assigned','all_jobs_since_producer_activation_listed'):require(activation[key]is True,'root must assign complete one-shot slot')
    false_flags(activation)
    require(same_json(activation['resource_policy'],POLICY)and activation['report']==str(REPORT),'resource/report selection differs')
    issued=timestamp(activation['issued_utc']);require(0<=(now-issued).total_seconds()<=120,'root activation older than120 seconds or from future')
    recipe=reference(snapshot,activation['recipe'],RECIPE)
    require(recipe['schema']=='hol_remaining100_completed_audit_launch_recipe_v1' and recipe['implementation_or_launch_authorized']is False,'wrong source template')
    require(same_json(recipe['resource_policy'],POLICY)and recipe['report']==str(REPORT),'recipe policy/report differs')
    guard=activation['guard'];require(guard==recipe['guard']and guard['path']==str(Path(__file__).absolute()),'guard reference differs')
    snapshot.file(guard['path'],guard['sha256'])
    root=reference(snapshot,activation['root_source_review'])
    require(root['schema']=='hol_remaining100_completed_audit_root_source_review_v1'and root['source_review_passed']is True and root['blocking_findings']==[],'completed-auditor source clearance required')
    false_flags(root)
    for item in (activation['recipe'],guard):require(root['checked_files'].get(item['path'])==item['sha256'],'root did not bind exact recipe/guard')
    for name,digest in PURE_PINS.items():require(root['checked_files'].get(str(CLOUD/(name+'.py')))==digest,'root did not bind exact audit helper')
    require(activation['producer_plan']=={'path':str(CLOUD/'remaining100-linux-plan-v3.json'),'sha256':PLAN_SHA},'producer plan differs')
    plan=reference(snapshot,activation['producer_plan'])
    require(activation['baseline_activation']=={'path':str(BASE_GATE),'sha256':BASE_GATE_SHA},'producer activation origin differs')
    base=reference(snapshot,activation['baseline_activation']);require(base['schema']=='hol_remaining100_root_one_shot_schedule_v1'and base['issuer']=='root'and base['serial_slot_assigned']is True,'wrong inherited producer activation')
    old_absence=reference(snapshot,base['fresh_root_absence']);leaders=list(old_absence['leaders']);require(len(leaders)==124,'wrong inherited124 group boundary')
    last=timestamp(base['issued_utc']);pids=[];sessions=[];producer_refs=None
    jobs=activation['completed_jobs'];require(type(jobs)is list and jobs,'missing complete producer/later-job history')
    for job in jobs:
        fields={'session_id','collection','outcome','launch_start','receipt_refs','all_command_receipts_listed','unrecorded_child_group_identity'}
        require(type(job)is dict and set(job)==fields,'completed job fields')
        session=integer(job['session_id'],'completed session',True);require(session not in sessions,'duplicate completed session');sessions.append(session)
        require(job['all_command_receipts_listed']is True and job['unrecorded_child_group_identity']is False,'unresolved or incomplete later job')
        collection=reference(snapshot,job['collection']);outcome=reference(snapshot,job['outcome']);start=reference(snapshot,job['launch_start'])
        require(collection['tool']=='write_stdin'and type(collection['session_id'])is int and collection['session_id']==session and collection['arguments']['session_id']==session,'explicit matching terminal collection required')
        returned=collection['tool_result'];code=integer(returned['exit_code'],'collected exit');require(code in(0,1)and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==code,'terminal exit mismatch')
        require(type(returned['chunk_id'])is str and returned['chunk_id']and type(returned['wall_time_seconds'])in(int,float)and 0<=returned['wall_time_seconds']<float('inf'),'terminal collection metadata')
        require(same_json(strict_json_loads(returned['output']),outcome),'collected stdout does not equal persisted outcome')
        false_flags(collection);false_flags(outcome);false_flags(start)
        began=timestamp(outcome['started_utc']);ended=timestamp(outcome['finished_utc']);collected=timestamp(collection['recorded_utc'])
        require(last<=began<=ended<=collected,'completed job chronology');last=collected
        pids.append(integer(start['launcher_pid'],'launcher PID',True))
        refs=job['receipt_refs'];require(type(refs)is list and refs,'zero-receipt/unknown-child jobs require another reviewed recipe')
        require(len({r['path']for r in refs})==len(refs),'repeated command receipt')
        for ref in refs:
            receipt=reference(snapshot,ref);require(type(receipt['schema'])is int and receipt['schema']==1 and receipt['runner_sha256']==RUNNER_SHA,'receipt runner identity')
            exit_code=integer(receipt['exit_code'],'receipt exit');require(receipt['status']in('command_passed_not_proof_accepted','command_failed','resource_stopped')and ((exit_code==0)==(receipt['status']=='command_passed_not_proof_accepted')),'receipt terminal consistency')
            require(began<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=ended,'receipt outside outer interval')
            false_flags(receipt);leaders.append(leader(receipt['leader']))
        if session==42729:
            require(len(sessions)==1 and code==0 and outcome['producer_exit_code']==0 and outcome['status']=='producer_exited_zero_not_proof_accepted','producer must be first and successfully collected')
            require(outcome['schema']=='hol_remaining100_actual_outer_outcome_v6'and outcome['producer_plan_sha256']==PLAN_SHA,'producer outer origin')
            require(same_json(outcome['command_argv'],plan['launch_argv']),'producer argv differs')
            producer_refs=refs
    require(sessions[0]==42729 and producer_refs is not None and len(producer_refs)==106,'complete106 producer receipts required')
    result=reference(snapshot,activation['producer_result'],BUILD/'remaining100-result.json')
    ledger=reference(snapshot,activation['producer_ledger'],BUILD/'remaining100-ledger.json')
    require(result['status']=='fresh_remaining100_exact516_exports_and_state_extension_passed'and 'exception'not in result and result['plan_sha256']==PLAN_SHA,'unsuccessful producer result')
    require(result['port_proof_acceptance']is False and result['full_port_complete']is False,'producer result boundary')
    require(activation['producer_ledger']['sha256']==result['ledger_sha256'],'ledger reference differs')
    commands=result['commands'];require(type(commands)is list and len(commands)==106,'completed106 manifest required')
    derived=[{'path':str(Path(e['attempt'])/'receipt.json'),'sha256':e['receipt_sha256']}for e in commands]
    require(same_json(derived,producer_refs),'complete ordered receipt list differs from result')
    for entry,row in zip(commands,plan['recipe']):
        require(entry['label']==row['label']and same_json(entry['command'],row['command'])and Path(entry['attempt']).parent==EVIDENCE,'producer command/order/evidence path differs')
    lower=snapshot.json(LOWER,LOWER_SHA);require(lower['session_id']==42729 and lower['actual_recorded_commands_at_least']==8 and lower['partial_observation_not_terminal_collection_or_complete_receipt_list']is True,'known8 lower bound')
    pairs={(x['path'],x['sha256'])for x in producer_refs}
    require(all((x['path'],x['sha256'])in pairs for x in lower['command_receipts']),'known recorded receipt omitted/replaced')
    for row in lower['command_receipts']:
        receipt=reference(snapshot,{'path':row['path'],'sha256':row['sha256']});require(same_json(row['leader'],receipt['leader'])and same_json(row['command'],receipt['command']),'known lower-bound identity/command differs')
    keys=[identity_key(x)for x in leaders];require(len(keys)==len(set(keys))and len({x['pgrp']for x in leaders})==len(leaders),'ambiguous/reused group identity')
    absence=reference(snapshot,activation['fresh_absence']);require(absence['schema']=='hol_remaining100_completed_audit_root_absence_v1','fresh complete audit absence required');false_flags(absence)
    require(sorted(identity_key(x)for x in absence['leaders'])==sorted(keys),'fresh absence omits/adds group')
    require(same_json(absence['groups'],sorted(x['pgrp']for x in leaders)),'fresh absence group list differs')
    for k in('members','errors','disappeared'):require(same_json(absence[k],[]),'incomplete fresh absence '+k)
    observations=absence['observations'];require(type(observations)is list and observations,'missing raw absence observations')
    parsed=[parse_observation(x)for x in observations];require(len({x['pid']for x in parsed})==len(parsed),'duplicate raw process PID')
    require(all(x['pgrp']not in absence['groups']and x['pid']not in pids for x in parsed),'completed group/launcher remains')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=issued,'absence predates terminal collection')
    return {'receipt_count':106,'serial_sessions':sessions,'prior_groups':len(leaders),'producer_result':activation['producer_result'],'producer_ledger':activation['producer_ledger']}

def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--activation',required=True);parser.add_argument('--activation-sha256',required=True);args=parser.parse_args()
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized bytecode-free Python required')
    require(Path(sys.executable).resolve(strict=True)==PYTHON,'selected Python identity');regular_bytes(PYTHON,PYTHON_SHA)
    for name,value in os.environ.items():
        require(not value or not(name in('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or name.startswith(('LD_','DYLD_'))),'active runtime override '+name)
    buffers={n:regular_bytes(CLOUD/(n+'.py'),h)for n,h in PURE_PINS.items()}
    pure=load_pure_buffers(buffers);snapshot=pure.Snapshot()
    activation_path=Path(args.activation)
    require(activation_path.is_relative_to(CLOUD/'evidence')and activation_path!=CLOUD/'evidence','activation outside repository evidence')
    activation=reference(snapshot,{'path':args.activation,'sha256':args.activation_sha256})
    validate_activation(snapshot,activation,pure.same_json,pure.strict_json_loads,datetime.datetime.now(datetime.timezone.utc))
    for name,digest in PURE_PINS.items():snapshot.file(CLOUD/(name+'.py'),digest)
    snapshot.finish()
    # Admission snapshot is separate from the unchanged auditor's final shared
    # snapshot. No output or group observation is claimed by the source template.
    require(not os.path.lexists(OUT)and OUT.parent.resolve(strict=True)==OUT.parent,'fresh real audit destination required')
    OUT.mkdir()
    sys.argv=[str(CLOUD/(AUDITOR+'.py')),'--build-dir',str(BUILD),'--evidence',str(EVIDENCE),'--report',str(REPORT)]
    exec(compile(buffers[AUDITOR],str(CLOUD/(AUDITOR+'.py')),'exec',dont_inherit=True,optimize=0),{'__name__':'__main__','__file__':str(CLOUD/(AUDITOR+'.py'))})
    # Deliberately no filesystem callbacks, reads or imports after auditor.main.

if __name__=='__main__':main()
