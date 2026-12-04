#!/usr/bin/env python3
"""Read-only audit of a completed independent helper SOURCE staging job.

This is not a helper-build audit. It never invokes Lake, clones, compilers,
generators or the shared lock. Current default audit replay uses read-only Git.
"""
import sys
sys.dont_write_bytecode=True
import argparse
import hashlib
import math
from pathlib import Path
import tomllib
import types

PATH=Path(__file__).with_name('native_helper_stage_contract_v1.py')
CONTRACT_SHA='84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575'
raw=PATH.read_bytes()
if hashlib.sha256(raw).hexdigest()!=CONTRACT_SHA:raise RuntimeError('reviewed helper staging contract changed')
c=types.ModuleType('helper_staging_contract_auditor');c.__file__=str(PATH)
exec(compile(raw,str(PATH),'exec'),c.__dict__)

def read(path):return c.r.protocol.strict_json(Path(path).read_bytes())

def read_bound(path,digest):return c.r.protocol.strict_json(c.r.read_verified(path,digest))

def completed_runner_gate(receipt):
    c.MEMORY.completed_receipt_gate(receipt)
    c.require(not any(key in receipt for key in ('stop_action','emergency_stop','cleanup_failure')), 'runner stop/cleanup contradiction')

def resource_gate(receipt,admission,samples,final):
    policy=c.stage_policy();c.require(receipt['policy']==policy,'wrong staging policy')
    head,paths,total=c.MEMORY.check_memory(admission)
    c.require(head>=policy['rss_cap_bytes']+policy['reserve_bytes'],'insufficient admitted headroom')
    final_head,_,_=c.MEMORY.check_memory(final,paths,total);c.MEMORY.check_oom_frame(admission,final)
    c.require(final_head>=policy['reserve_bytes'],'final visible reserve violated')
    c.MEMORY.check_sample_history(samples,admission,receipt['elapsed_seconds'])
    c.require(receipt['elapsed_seconds']<=policy['timeout_seconds'],'completed elapsed exceeds policy')
    peak=0;minimum=head;leader_row=c.process_identity(receipt['leader']);leader=leader_row['pid']
    c.require(leader_row['pgrp']==leader,'leader is not its owned group leader')
    for sample in samples:
        current,_,_=c.MEMORY.check_memory(sample['memory'],paths,total)
        members=sample['members'];c.require(type(members) is list,'invalid process members')
        seen=set();rss=0
        for member in members:
            c.process_identity(member)
            pid=member['pid'];c.require(type(pid) is int and pid>0 and pid not in seen,'invalid or duplicate process ID');seen.add(pid)
            c.require(type(member['pgrp']) is int and member['pgrp']==leader,'foreign group')
            if pid==leader:c.require(all(member[k]==leader_row[k] for k in ('ppid','pgrp','start_ticks')), 'sample leader identity changed')
            rss+=c.MEMORY.nonnegative_int(member['rss_bytes'],'member RSS')
        c.require(rss<=policy['rss_cap_bytes'] and current>=policy['reserve_bytes'],'sample violated resources')
        peak=max(peak,rss);minimum=min(minimum,current)
    c.require(c.MEMORY.nonnegative_int(receipt['sampled_peak_group_rss_bytes'],'peak RSS')==peak and
              c.MEMORY.nonnegative_int(receipt['minimum_headroom_bytes'],'minimum headroom')==minimum,'resource summary mismatch')
    return {'samples':len(samples),'peak_rss_bytes':peak,'minimum_headroom_bytes':minimum,
            'elapsed_seconds':receipt['elapsed_seconds'],'visible_oom_events_unchanged':True}

def command_gate(row,expected,index,control,parent,leader):
    c.process_identity(leader)
    c.require(type(parent) is int and parent>0 and parent==leader['ppid'] and leader['pgrp']==leader['pid'], 'invalid command leader/parent')
    c.require(row['argv']==expected and row['cwd']==str(c.ROOT) and
              row['environment']==c.git_environment(control),'Git command/environment differs')
    c.require(type(row['return_code']) is int and row['return_code']==0 and
              row['unexpected_descendants'] is False,'unsuccessful staging command')
    elapsed=row['elapsed_seconds']
    c.require(type(elapsed) in (int,float) and math.isfinite(elapsed) and 0<=elapsed<=1800,'invalid child elapsed')
    path=control/('command-%02d.log'%index)
    c.require(row['log']==str(path),'wrong Git log path')
    c.r.verified_file(path,row['log_identity']['sha256'])
    st=path.stat();sig=[st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns]
    c.require(sig==row['log_identity']['stat'] and st.st_nlink==1 and st.st_size==row['log_identity']['bytes']<=16*1024**2,'Git log identity/size changed')
    child=row['child']
    c.process_identity(child)
    c.require(child['pid'] not in (parent,leader['pid']) and child['start_ticks']>=leader['start_ticks'], 'child identity collision/order')
    c.require(child['ppid']==leader['pid'] and child['pgrp']==leader['pid'],'wrong recorded child parent/group')
    # A child may spawn Git helpers while running. None may survive direct-child
    # completion, including adopted/escaped visible descendants and zombies.
    before={p['pid']:p for p in row['before_reap']}
    after={p['pid']:p for p in row['after_reap']}
    for item in [*row['before_reap'],*row['after_reap']]:c.process_identity(item)
    c.require(len(before)==len(row['before_reap']) and set(before)=={leader['pid'],child['pid']} and
              len(after)==len(row['after_reap']) and set(after)=={leader['pid']},'leftover descendant evidence')
    for table in (before,after):
        c.require(all(table[leader['pid']][k]==leader[k] for k in ('ppid','pgrp','start_ticks')), 'worker identity changed')
    c.require(before[child['pid']]['start_ticks']==child['start_ticks'] and before[child['pid']]['ppid']==leader['pid'] and
              before[child['pid']]['pgrp']==leader['pid'] and before[child['pid']]['state']=='Z','child identity/state changed at reap')

def audit(plan_path,plan_sha,receipt_path,receipt_sha):
    c.r.reject_overrides(__import__('os').environ)
    plan,plan_path=c.read_plan(plan_path,plan_sha)
    receipt_path=c.MEMORY.canonical_receipt_path(receipt_path,plan['evidence'])
    receipt=c.r.protocol.strict_json(c.r.read_verified(receipt_path,receipt_sha))
    completed_runner_gate(receipt)
    expected={'command':c.worker_argv(plan,plan_path,plan_sha),'cwd':str(c.ROOT),
              'inputs':c.inputs(plan,plan_path,plan_sha),'expected_outputs':c.outputs(plan),
              'policy':c.stage_policy(),'executable':plan['controls']['python'],'runner_sha256':c.FROZEN['linux_job.py']}
    for key,value in expected.items():c.require(receipt.get(key)==value,'runner contract differs: '+key)
    c.require(set(receipt['outputs'])==set(c.outputs(plan)), 'runner output map differs')
    for path,digest in {**receipt['inputs'],**receipt['outputs']}.items():c.r.verified_file(path,digest)
    c.verify_git_tools(plan)
    required={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'}
    evidence=receipt['evidence_files'];c.require(type(evidence) is dict and required<=set(evidence),'missing raw evidence')
    for name,digest in evidence.items():
        c.require(Path(name).name==name and name not in ('.','..'),'invalid evidence filename')
        c.r.verified_file(receipt_path.parent/name,digest)
    request=read_bound(receipt_path.parent/'request.json',evidence['request.json'])
    c.require(type(request.get('schema')) is int and request['schema']==1 and request.get('status')=='not_started' and
              request.get('exit_code','missing') is None and request.get('failure','missing') is None and
              request.get('proof_acceptance') is False and request.get('full_port_complete') is False, 'invalid raw request schema/status')
    for key,value in expected.items():c.require(request.get(key)==value,'raw request differs: '+key)
    resources=resource_gate(receipt,read_bound(receipt_path.parent/'admission.json',evidence['admission.json']),
        [c.r.protocol.strict_json(line) for line in c.r.read_verified(receipt_path.parent/'samples.jsonl',evidence['samples.jsonl']).splitlines()],
        read_bound(receipt_path.parent/'final-memory.json',evidence['final-memory.json']))
    run=Path(plan['run']);control=run/'control'
    record=read_bound(control/'stage.json',receipt['outputs'][str(control/'stage.json')])
    sources=read_bound(control/'sources.json',receipt['outputs'][str(control/'sources.json')])
    c.require(record.get('schema')=='native_helper_source_stage_record_v1' and record.get('status')=='source_staged_not_built' and
              'error' not in record and record.get('plan')==str(plan_path) and record.get('plan_sha256')==plan_sha and
              record.get('inputs')==expected['inputs'],'wrong staging result')
    c.require(record.get('helper_builds_started') is False and record.get('proof_acceptance') is False and
              record.get('full_port_complete') is False and type(record.get('initial_project_artifact_reuse_count')) is int and
              record['initial_project_artifact_reuse_count']==0,'staging scope overstatement')
    c.require(record['sources_sha256']==c.sha(control/'sources.json'),'source snapshot linkage')
    contract=record['parent_contract'];leader=receipt['leader']
    c.require(contract['runner_pid']==leader['ppid'] and contract['worker_pid']==leader['pid'] and
              contract['worker_start_ticks']==leader['start_ticks'] and
              contract['request_path']==str(receipt_path.parent/'request.json') and
              contract['request_sha256']==evidence['request.json'],'parent/request linkage')
    c.require({p.name for p in c.r.safe(run).iterdir()}=={'con-leche','con-agua','control'},'unexpected run entries')
    commands=[command for name,dest in c.projects(run).items() for command in c.clone_commands(name,c.origins()[name],dest)]
    c.require(len(record['commands'])==len(commands)==9,'incomplete source staging commands')
    for index,(row,command) in enumerate(zip(record['commands'],commands)):
        command_gate(row,command,index,control,leader['ppid'],leader)
    c.require(sum(row['elapsed_seconds'] for row in record['commands'])<=receipt['elapsed_seconds'], 'child durations exceed guarded interval')
    expected_control={'stage.json','started.json','sources.json','home','tmp','config',*(('command-%02d.log'%n) for n in range(9))}
    c.require({p.name for p in c.r.safe(control).iterdir()}==expected_control,'unexpected control files')
    for name in ('home','tmp','config'):
        directory=c.r.safe(control/name);c.require(directory.is_dir() and not any(directory.iterdir()),'unexpected private staging cache')
    started=read_bound(control/'started.json',record['started_sha256'])
    initial_keys={'schema','status','started_utc','plan','plan_sha256','inputs','parent_contract','prerequisites_before',
                  'origins_before','tool_before','commands','initial_project_artifact_reuse_count','acquisition',
                  'helper_builds_started','proof_acceptance','full_port_complete'}
    c.require(set(started)==initial_keys and started['status']=='staging' and started['commands']==[] and
              all(started[key]==record[key] for key in started if key not in ('status','commands')),'initial receipt changed')
    current=c.source_state(run,True)
    c.require(sources.get('schema')=='native_helper_fresh_sources_v1' and sources.get('sources')==current and
              sources.get('build_artifacts')=={} and type(sources.get('project_artifacts_inherited')) is int and
              sources['project_artifacts_inherited']==0,'fresh source state differs')
    git_now={name:c.core.file_inventory(project/'.git') for name,project in c.projects(run).items()}
    c.require(sources['git_files']==git_now,'staged Git object/config metadata changed')
    roots={name:c.helper_roots(name,tomllib.loads((project/'lakefile.toml').read_text()),c.source_inventory(name))
           for name,project in c.projects(run).items() if name!='Kraken'}
    c.require(sources['helper_roots']==roots,'helper roots differ from exact pinned sources/config')
    tools=c.tool_state();c.require(record['tool_before']==record['tool_after']==tools,'tool state differs')
    # Authenticate both actual completed defaults again; a worker summary is not
    # sufficient, and a current-tree change is a hard failure rather than reuse.
    prerequisites=c.prerequisite_gate(plan)
    c.require(record['prerequisites_before']==record['prerequisites_after']==prerequisites,'default audits differ')
    origin_now={name:c.core.verify_source(project,c.source_inventory(name),c.profile(name),name!='Kraken') for name,project in c.origins().items()}
    c.require(record['origins_before']==record['origins_after']==origin_now,'accepted source metadata differs')
    for path,digest in {**receipt['inputs'],**receipt['outputs']}.items():c.r.verified_file(path,digest)
    c.r.verified_file(receipt_path,receipt_sha)
    return {'schema':'native_helper_source_stage_audit_v1','status':'source_staging_audited_not_built',
            'plan':str(plan_path),'plan_sha256':plan_sha,'receipt':str(receipt_path),'receipt_sha256':receipt_sha,
            'auditor_sha256':c.sha(__file__),'sources_sha256':c.sha(control/'sources.json'),'stage_sha256':c.sha(control/'stage.json'),
            'prerequisites':prerequisites,'resource_evidence':resources,'helper_roots':roots,
            'fresh_source_files':{name:len(row['files']) for name,row in current.items()},
            'source_staging_authenticated':True,'helper_builds_started':False,'helper_build_accepted':False,
            'proof_acceptance':False,'full_port_complete':False}

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    for name in ('plan','receipt'):parser.add_argument('--'+name,type=Path,required=True);parser.add_argument('--'+name+'-sha256',required=True)
    args=parser.parse_args();print(__import__('json').dumps(audit(args.plan,args.plan_sha256,args.receipt,args.receipt_sha256),indent=2,sort_keys=True))

if __name__=='__main__':main()
