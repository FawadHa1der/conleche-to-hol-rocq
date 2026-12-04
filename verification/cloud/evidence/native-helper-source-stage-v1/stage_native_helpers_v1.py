#!/usr/bin/env python3
"""Guarded independent source clones only; no Lean, generator or dispatcher.

This source has no concrete execution authorization. A future external reviewed
plan and actual default audit chains are mandatory. Never rerun in a used root.
"""
import sys
sys.dont_write_bytecode=True
import argparse
import datetime
import hashlib
import os
from pathlib import Path
import stat
import subprocess
import time
import tomllib
import types

PATH=Path(__file__).with_name('native_helper_stage_contract_v1.py')
CONTRACT_SHA='84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575'
raw=PATH.read_bytes()
if hashlib.sha256(raw).hexdigest()!=CONTRACT_SHA:raise RuntimeError('reviewed helper staging contract changed')
c=types.ModuleType('helper_staging_contract_worker');c.__file__=str(PATH)
exec(compile(raw,str(PATH),'exec'),c.__dict__)

def parent_contract(plan,path,digest):
    parent=c.r.process_info(os.getppid());own=c.r.process_info(os.getpid())
    c.require(parent is not None and own is not None,'missing live parent/worker')
    python=c.r.verified_file(plan['controls']['python']['path'],plan['controls']['python']['sha256'])
    for process in (parent,own):
        c.require((Path('/proc')/str(process['pid'])/'exe').resolve(strict=True)==python,'live Python differs')
    def argv(pid):return [os.fsdecode(x) for x in (Path('/proc')/str(pid)/'cmdline').read_bytes().split(b'\0') if x]
    c.require(argv(own['pid'])==c.worker_argv(plan,path,digest) and Path.cwd()==c.ROOT,'actual worker command/cwd differs')
    lock=c.r.safe(c.r.LOCK).stat();key=(os.major(lock.st_dev),os.minor(lock.st_dev),lock.st_ino)
    attempts=list(c.r.safe(plan['evidence']).iterdir())
    c.require(len(attempts)==1 and c.r.safe(attempts[0]).is_dir(),'one fresh runner attempt required')
    attempt=attempts[0]
    c.require(not (attempt/'receipt.json').exists() and not (attempt/'receipt.json').is_symlink(),'stale completed attempt')
    request_path=c.r.safe(attempt/'request.json');request_raw=request_path.read_bytes()
    request_sha=hashlib.sha256(request_raw).hexdigest();request=c.r.protocol.strict_json(request_raw)
    result=c.parent_snapshot(plan,path,digest,argv(parent['pid']),parent,own,key,Path('/proc/locks').read_text(),request)
    c.r.descendant_gate(c.r.processes(),parent,own)
    c.require(c.sha(request_path)==request_sha,'request changed during parent check')
    return parent,own,{**result,'request_path':str(request_path),'request_sha256':request_sha}

def origin_state():
    result={}
    for name,path in c.origins().items():
        c.independent_git(path)
        result[name]=c.core.verify_source(path,c.source_inventory(name),c.profile(name),name!='Kraken')
    return result

def captured_log(stream,path):
    stream.flush();os.fsync(stream.fileno());before=os.fstat(stream.fileno())
    signature=lambda st:(st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    c.require(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and
              signature(before)==signature(c.r.safe(path).lstat()),'log descriptor/path identity changed')
    c.require(before.st_size<=16*1024**2,'Git log exceeds16MiB')
    stream.seek(0);data=stream.read()
    c.require(signature(before)==signature(os.fstat(stream.fileno()))==signature(path.lstat()),'log changed while hashing')
    return {'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'stat':list(signature(before))}

def execute(argv,control,index,parent,own):
    log_path=control/('command-%02d.log'%index);started=time.monotonic()
    with log_path.open('x+b') as log:
        process=subprocess.Popen(argv,cwd=c.ROOT,env=c.git_environment(control),stdin=subprocess.DEVNULL,
                                 stdout=log,stderr=subprocess.STDOUT,start_new_session=False,close_fds=True)
        child=c.r.process_info(process.pid)
        c.require(child is not None and child['ppid']==own['pid'] and child['pgrp']==own['pid'],'Git child identity/group differs')
        # Git may spawn pack helpers inside the owned group. The external runner
        # monitors those. Inspect leftovers while the direct child is unreaped.
        os.waitid(os.P_PID,process.pid,os.WEXITED|os.WNOWAIT)
        before=c.r.descendant_gate(c.r.processes(),parent,own,child)
        code=process.wait()
        after=c.r.descendant_gate(c.r.processes(),parent,own)
        c.require(all(row['pid']==own['pid'] for row in after),'Git descendants remain')
        log_record=captured_log(log,log_path)
    return {'argv':argv,'cwd':str(c.ROOT),'environment':c.git_environment(control),
            'return_code':code,'elapsed_seconds':time.monotonic()-started,
            'log':str(log_path),'log_identity':log_record,'child':child,
            'before_reap':before,'after_reap':after,'unexpected_descendants':False}

def prepare(plan_path,digest):
    c.r.reject_overrides(os.environ)
    plan,path=c.read_plan(plan_path,digest);run=c.r.safe(plan['run'])
    c.require(not run.exists(),'staging root already exists; never resume or clean')
    for name,value in c.inputs(plan,path,digest).items():c.r.verified_file(name,value)
    c.verify_git_tools(plan)
    parent,own,contract=parent_contract(plan,path,digest)
    prerequisites=c.prerequisite_gate(plan)
    before=origin_state();tools=c.tool_state()
    for name,value in c.inputs(plan,path,digest).items():c.r.verified_file(name,value)
    return plan,path,run,parent,own,contract,prerequisites,before,tools

def run(plan_path,digest):
    plan,path,root,parent,own,contract,prerequisites,before,tools=prepare(plan_path,digest)
    # First staging write, after both actual default audits and all input checks.
    root.mkdir(parents=False,exist_ok=False);control=root/'control';control.mkdir()
    for name in ('home','tmp','config'):(control/name).mkdir()
    record={'schema':'native_helper_source_stage_record_v1','status':'staging',
            'started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'plan':str(path),'plan_sha256':digest,'inputs':c.inputs(plan,path,digest),
            'parent_contract':contract,'prerequisites_before':prerequisites,'origins_before':before,
            'tool_before':tools,'commands':[],'initial_project_artifact_reuse_count':0,
            'acquisition':'independent local Git transport; official origin metadata set afterward',
            'helper_builds_started':False,'proof_acceptance':False,'full_port_complete':False}
    c.json_write_exclusive(control/'started.json',record)
    record['started_sha256']=c.sha(control/'started.json')
    try:
        for name,destination in c.projects(root).items():
            if name=='Kraken':destination.parent.mkdir(parents=True,exist_ok=False)
            for command in c.clone_commands(name,c.origins()[name],destination):
                result=execute(command,control,len(record['commands']),parent,own)
                record['commands'].append(result)
                c.require(type(result['return_code']) is int and result['return_code']==0,'source clone/checkout/config command failed')
            if name!='Kraken':(destination/'_tmp').mkdir()
        sources=c.source_state(root,True)
        roots={name:c.helper_roots(name,tomllib.loads((project/'lakefile.toml').read_text()),c.source_inventory(name))
               for name,project in c.projects(root).items() if name!='Kraken'}
        git_files={name:c.core.file_inventory(project/'.git') for name,project in c.projects(root).items()}
        source_record={'schema':'native_helper_fresh_sources_v1','sources':sources,'git_files':git_files,
                       'helper_roots':roots,'build_artifacts':{},'project_artifacts_inherited':0}
        c.json_write_exclusive(control/'sources.json',source_record)
        record['sources_sha256']=c.sha(control/'sources.json')
        record['origins_after']=origin_state();c.require(before==record['origins_after'],'accepted source metadata changed')
        record['tool_after']=c.tool_state();c.require(record['tool_after']==tools,'selected tool state changed')
        record['prerequisites_after']=c.prerequisite_gate(plan)
        c.require(prerequisites==record['prerequisites_after'],'accepted default audit chain changed')
        for name,value in record['inputs'].items():c.r.verified_file(name,value)
        c.verify_git_tools(plan)
        c.r.descendant_gate(c.r.processes(),parent,own)
        record['status']='source_staged_not_built'
    except BaseException as error:
        record['status']='failed';record['error']=type(error).__name__+': '+str(error)
        raise
    finally:
        record['finished_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
        c.json_write_exclusive(control/'stage.json',record)

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--plan',type=Path,required=True);parser.add_argument('--plan-sha256',required=True)
    args=parser.parse_args();run(args.plan,args.plan_sha256)

if __name__=='__main__':main()
