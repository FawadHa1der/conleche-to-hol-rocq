#!/usr/bin/env python3
"""One pinned native child under the unchanged Linux runner; record raw data.

Exit zero means durable raw recording and observed cleanup only, never a
fixture verdict. Outer resource failures always invalidate a child outcome.
No child starts without an externally anchored concrete plan, exact parent
runner request/argv/lock, both audit summaries and all pinned input bytes.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import stat
import subprocess
import time
import types

CLOUD=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
RUNTIME_SHA='c9d354c6e4269149c2cb17c3c563088230ca01dc7881e6caf8deb3a25d1852f1'

def sha(path):
    with Path(path).open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()

_runtime_bytes=(CLOUD/'native_followon_runtime_v1.py').read_bytes()
if hashlib.sha256(_runtime_bytes).hexdigest()!=RUNTIME_SHA:
    raise RuntimeError('shared runtime source changed')
r=types.ModuleType('native_followon_worker_runtime');r.__file__=str(CLOUD/'native_followon_runtime_v1.py')
exec(compile(_runtime_bytes,r.__file__,'exec'),r.__dict__)
if sha(CLOUD/'native_followon_runtime_v1.py')!=RUNTIME_SHA:
    raise RuntimeError('shared runtime changed while loading')
SELF_SHA=sha(__file__)
MAX_LOG_BYTES=16*1024**2

def exclusive_json(path,value):
    with Path(path).open('x') as stream:
        json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n');stream.flush();os.fsync(stream.fileno())

def parent_contract(plan,path,plan_sha,catalogue):
    parent=r.process_info(os.getppid());own=r.process_info(os.getpid())
    r.require(parent is not None and own is not None,'missing parent/worker process')
    argv=[os.fsdecode(item) for item in (Path('/proc')/str(parent['pid'])/'cmdline').read_bytes().split(b'\0') if item]
    python=r.verified_file(plan['controls']['python']['path'],plan['controls']['python']['sha256'])
    for pid in (parent['pid'],own['pid']):
        r.require((Path('/proc')/str(pid)/'exe').resolve(strict=True)==python,'live Python executable differs')
    r.require(Path.cwd()==r.ROOT,'worker cwd differs')
    expected=r.worker_argv(plan,path,plan_sha)
    actual=[os.fsdecode(item) for item in (Path('/proc')/str(own['pid'])/'cmdline').read_bytes().split(b'\0') if item]
    r.require(actual==expected,'actual worker command differs')
    lock=r.safe(r.LOCK).stat();key=(os.major(lock.st_dev),os.minor(lock.st_dev),lock.st_ino)
    evidence=r.safe(plan['evidence'])
    attempts=list(evidence.iterdir())
    r.require(len(attempts)==1 and r.safe(attempts[0]).is_dir(),'job evidence must contain exactly its fresh runner attempt')
    attempt=attempts[0]
    r.require(not (attempt/'receipt.json').exists() and not (attempt/'receipt.json').is_symlink(),'completed/stale runner attempt')
    request_path=r.safe(attempt/'request.json');request_raw=request_path.read_bytes()
    request_sha=hashlib.sha256(request_raw).hexdigest()
    request=r.protocol.strict_json(request_raw)
    identity=r.verify_parent_snapshot(plan,path,plan_sha,catalogue,argv,parent,own,key,Path('/proc/locks').read_text(),request)
    r.descendant_gate(r.processes(),parent,own)
    r.require(sha(request_path)==request_sha,'request changed during parent check')
    return parent,own,{**identity,'request_path':str(request_path),'request_sha256':request_sha,
                      'admission_sha256':sha(r.safe(attempt/'admission.json'))}

def prepare(plan_path,plan_sha):
    """Read-only gates. Must finish before output creation or Popen."""
    r.require(sha(__file__)==SELF_SHA,'worker source changed')
    r.reject_overrides(os.environ)
    path=r.safe(plan_path)
    plan=r.protocol.strict_json(r.read_verified(path,plan_sha))
    catalogue=r.protocol.read_pinned_catalogue()
    output,evidence=r.validate_plan(plan,path,plan_sha,catalogue,Path(__file__).resolve())
    r.safe(output);r.safe(evidence)
    r.require(not output.exists() and not output.is_symlink(),'fresh absent worker output required')
    anchors={}
    for name,item in plan['prerequisite_audits'].items():
        anchors[name]={'raw':r.read_verified(item['path'],item['sha256']),'sha256':item['sha256']}
    summary=r.protocol.check_prerequisite_summaries(anchors)
    for name,digest in r.expected_inputs(plan,path,plan_sha).items():r.verified_file(name,digest)
    binary=Path(plan['binary']['path'])
    with binary.open('rb') as stream:r.require(stream.read(4)==b'\x7fELF','child must be the exact native ELF, not a shell/script wrapper')
    r.require(os.access(binary,os.X_OK),'native ELF is not executable')
    parent,own,contract=parent_contract(plan,path,plan_sha,catalogue)
    return plan,path,catalogue,parent,own,contract,summary

def child_exited(pid):
    return os.waitid(os.P_PID,pid,os.WEXITED|os.WNOHANG|os.WNOWAIT) is not None

def output_layout(output,environment_identities):
    expected={'stdout.bin','stderr.bin','home','tmp','cache','config'}
    r.require({p.name for p in output.iterdir()}==expected,'unexpected or missing worker output')
    for name in ('home','tmp','cache','config'):
        path=r.safe(output/name)
        r.require(path.is_dir() and not any(path.iterdir()),'unexpected child cache/temp output')
        value=path.stat()
        r.require((value.st_dev,value.st_ino)==environment_identities[name],'environment directory replaced')
    for name in ('stdout.bin','stderr.bin'):
        path=r.safe(output/name)
        r.require(path.is_file(),'nonregular child log')

def captured_log(stream,path):
    stream.flush();os.fsync(stream.fileno())
    before=os.fstat(stream.fileno());named=r.safe(path).lstat()
    signature=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    r.require(stat.S_ISREG(named.st_mode) and before.st_nlink==1 and signature(before)==signature(named),
              'log path is not its original exclusive file descriptor')
    r.require(before.st_size<=MAX_LOG_BYTES,'completed native log exceeded16MiB bound')
    stream.seek(0);raw=stream.read()
    r.require(signature(os.fstat(stream.fileno()))==signature(before) and signature(r.safe(path).lstat())==signature(before),
              'log descriptor/path changed during capture')
    return raw,{'dev':before.st_dev,'ino':before.st_ino,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

def execute_child(plan,parent,own,stdout,stderr):
    """Keep direct child unreaped through final full descendant inspection."""
    output=Path(plan['output']);timeout=plan['policy']['child_timeout_seconds']
    started=time.monotonic();timer=None;descriptor=None;proc=None
    sampled=0;last=[]
    try:
        proc=subprocess.Popen(plan['child_argv'],cwd=output,env=plan['environment'],stdin=subprocess.DEVNULL,
                              stdout=stdout,stderr=stderr,start_new_session=False,close_fds=True)
        child=r.process_info(proc.pid)
        r.require(child is not None,'child vanished before identity capture')
        descriptor=os.pidfd_open(proc.pid)
        # Verify once more after pidfd_open; an unreaped direct child reserves its PID.
        again=r.process_info(proc.pid)
        r.require(again is not None and all(again[k]==child[k] for k in ('pid','ppid','pgrp','start_ticks')),
                  'child identity changed during launch')
        while True:
            last=r.descendant_gate(r.processes(),parent,own,child);sampled+=1
            for stream in (stdout,stderr):r.require(os.fstat(stream.fileno()).st_size<=MAX_LOG_BYTES,'native log exceeded16MiB bound')
            if child_exited(proc.pid):break
            elapsed=time.monotonic()-started
            if elapsed>=timeout and timer is None:
                timer={'elapsed_seconds':elapsed,'signal':int(signal.SIGKILL),'target_pid':proc.pid,'target_start_ticks':child['start_ticks']}
                signal.pidfd_send_signal(descriptor,signal.SIGKILL)
            # The outer timeout has a30s margin; never replace its authoritative stop.
            time.sleep(0.02)
        # This rejects unexpected zombies too; linux_job alone permits/reaps them.
        before_reap=r.descendant_gate(r.processes(),parent,own,child)
        code=proc.wait()
        after_reap=r.descendant_gate(r.processes(),parent,own)
        r.require(all(row['pid']==own['pid'] for row in after_reap),'descendants remain after direct-child reap')
        elapsed=time.monotonic()-started
        if timer is not None:r.require(code==-int(signal.SIGKILL),'timer raced with normal completion; not a documented timeout')
        kind='fixture_timeout' if timer is not None else ('signal' if code<0 else 'exited')
        return {'termination':kind,'return_code':code,'signal':-code if code<0 else None,'timer_fired':timer is not None,
                'timer_action':timer,'elapsed_seconds':elapsed,'timeout_seconds':timeout,
                'child_identity':child,'descendant_samples':sampled,'before_reap':before_reap,'after_reap':after_reap,
                'unexpected_descendant_observed':False,'descendant_scope':'sampled visible runner descendants and owned group, including zombies; not a hard no-fork guarantee'}
    finally:
        if descriptor is not None:os.close(descriptor)
        # On any failure, leave final owned-process cleanup to the actual guarded
        # parent. Do not turn cleanup into success or launch a second subprocess.

def run(plan_path,plan_sha):
    plan,path,catalogue,parent,own,contract,summary=prepare(plan_path,plan_sha)
    output=Path(plan['output']);output.mkdir(parents=False,exist_ok=False)
    for name in ('home','tmp','cache','config'):(output/name).mkdir()
    environment_identities={name:((output/name).stat().st_dev,(output/name).stat().st_ino) for name in ('home','tmp','cache','config')}
    record={'schema':'native_fixture_raw_record_v1','started_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
            'worker_sha256':SELF_SHA,'runtime_sha256':RUNTIME_SHA,'plan':str(path),'plan_sha256':plan_sha,
            'job_id':plan['job_id'],'fixture_id':plan['fixture_id'],'lane':plan['lane'],'entry':plan['entry'],'role':plan['role'],
            'child_argv':plan['child_argv'],'environment':plan['environment'],'inputs':r.expected_inputs(plan,path,plan_sha),
            'parent_contract':contract,'prerequisite_summary_gate':summary,'artifact_preflight':plan['artifact_preflight'],
            'artifact_preflight_scope':'hash-bound external reviewed input; raw worker does not certify generation or semantic identity',
            'status':'recording','cache_hit':False,'actual_evidence_authenticated':False,'proof_acceptance':False,'full_port_complete':False}
    try:
        with (output/'stdout.bin').open('x+b') as stdout,(output/'stderr.bin').open('x+b') as stderr:
            raw=execute_child(plan,parent,own,stdout,stderr)
            out_bytes,out_identity=captured_log(stdout,output/'stdout.bin')
            err_bytes,err_identity=captured_log(stderr,output/'stderr.bin')
        raw['stdout']=out_bytes.decode('utf-8')
        raw['stderr']=err_bytes.decode('utf-8')
        r.protocol.validate_outcome(raw)
        for name,digest in record['inputs'].items():r.verified_file(name,digest)
        output_layout(output,environment_identities)
        r.verified_file(output/'stdout.bin',out_identity['sha256']);r.verified_file(output/'stderr.bin',err_identity['sha256'])
        r.descendant_gate(r.processes(),parent,own)
        record.update(status='raw_outcome_recorded_not_verdict',raw=raw,
                      stdout_sha256=out_identity['sha256'],stderr_sha256=err_identity['sha256'],
                      log_descriptor_identities={'stdout.bin':out_identity,'stderr.bin':err_identity},
                      inputs_unchanged=True,unexpected_descendant_observed=False,final_observed_descendants=[],
                      outer_receipt_required_for_any_empirical_use=True)
        exclusive_json(output/'raw-outcome.json',record)
        directory=os.open(output,os.O_RDONLY|os.O_DIRECTORY)
        try:os.fsync(directory)
        finally:os.close(directory)
        return 0
    except BaseException as exc:
        record.update(status='raw_recording_failed',failure=type(exc).__name__+': '+str(exc),
                      outer_runner_cleanup_and_failure_receipt_required=True)
        if not (output/'raw-outcome.json').exists():exclusive_json(output/'raw-outcome.json',record)
        raise

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--plan',type=Path,required=True);parser.add_argument('--plan-sha256',required=True)
    args=parser.parse_args()
    def interrupted(signum,frame):raise InterruptedError('outer signal '+str(signum))
    signal.signal(signal.SIGTERM,interrupted)
    return run(args.plan,args.plan_sha256)

if __name__=='__main__':
    sys.exit(main())
