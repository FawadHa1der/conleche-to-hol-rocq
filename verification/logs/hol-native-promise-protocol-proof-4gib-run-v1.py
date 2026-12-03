"""One reviewed proof-only retry using preserved compiled objects; no builds/retries."""
from pathlib import Path
import argparse,hashlib,json,os,signal,subprocess,sys,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def put(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2);f.write('\n')
def pin(p):return dict(path=str(p),sha256=sha(p))
ap=argparse.ArgumentParser();ap.add_argument('--package-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');args=ap.parse_args()
P=L/'hol-native-promise-protocol-proof-4gib-package-v1.json';assert sha(P)==args.package_sha256;package=load(P)
assert sha(__file__)==package['wrapper']['sha256']
assert args.run_reviewed,'one proof retry requires separate root grant'
for f,h in package['files'].items():assert sha(f)==h,('package pin',f)
plan=load(package['plan']['path']);stage=plan['future_stage'];q=load(plan['new_proposal']['path'])
for f in [plan['unused_request_directory'],plan['unused_session_directory'],stage['stdoutstderr'],stage['wrapper'],stage['receipt'],package['result']]+plan['future_archives']:assert not Path(f).exists(),('already used',f)
closing=False
def interrupted(signum,frame):
 if not closing:raise RuntimeError('proof-only retry interrupted '+str(signum))
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGINT,interrupted)
def helper_group(pid):
 text=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,state=,comm='],text=True,timeout=10)
 return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),state=s[3],command=s[4])for line in text.splitlines()if len(s:=line.split(None,4))==5 and int(s[2])==pid]
def run_helper(stage,command):
 global closing
 log=Path(stage['stdoutstderr']);durable=Path(stage['receipt']);wrapper=Path(stage['wrapper']);assert not any(x.exists()for x in [log,durable,wrapper])
 p=None;err=None;stop_forwarded=False;start=time.monotonic()
 try:
  with log.open('xb')as out:
   p=subprocess.Popen(command,cwd=R,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
   print(json.dumps(dict(stage=stage['name'],helper_pid=p.pid,status='started')),flush=True)
   p.wait()
 except BaseException:err=traceback.format_exc()
 finally:
  closing=True
  if p is not None:
   if p.poll()is None:
    # Signal only our exact unreaped helper. Its reviewed handler/finally reaps
    # the authenticated compiler/proof groups; no retained parent is signalled.
    p.send_signal(signal.SIGTERM);stop_forwarded=True
   p.wait()
  remaining=None;group_error=None
  try:remaining=helper_group(p.pid)if p is not None else []
  except BaseException:group_error=traceback.format_exc()
  result=dict(status='single_recipe_helper_terminal',stage=stage['name'],command=command,helper_pid=p.pid if p else None,helper_exit_code=p.returncode if p else None,helper_reaped=p is not None,remaining_helper_group=remaining,helper_group_readback_error=group_error,stop_forwarded_to_exact_helper=stop_forwarded,exception=err,seconds=round(time.monotonic()-start,3),stdoutstderr=str(log),stdoutstderr_sha256=sha(log)if log.exists()else None,automatic_retry_performed=False,acceptance_promotion_performed=False)
  raw=Path(stage['raw_receipt'])
  if raw.exists():
   with durable.open('xb')as out:out.write(raw.read_bytes())
   result.update(raw_checkpoint=str(raw),raw_checkpoint_sha256=sha(raw),durable_checkpoint=str(durable),durable_checkpoint_sha256=sha(durable))
   if stage['name']=='proof':
    result['archived_raw_files']=[]
    for name in ['target.log','request.txt','child-identity.txt','export-ledger.json']:
     f=raw.parent/name
     if f.exists():
      dest=L/('hol-native-promise-protocol-proof-attempt11-'+name)
      with dest.open('xb')as out:out.write(f.read_bytes())
      result['archived_raw_files'].append(dict(path=str(dest),sha256=sha(dest),original=str(f)))
  else:result['raw_checkpoint_absent']=True
  put(wrapper,result);closing=False
 print(json.dumps(dict(stage=stage['name'],helper_exit_code=result['helper_exit_code'],helper_reaped=result['helper_reaped'],wrapper=str(wrapper),wrapper_sha256=sha(wrapper))),flush=True)
 assert err is None and group_error is None and result['helper_exit_code']==0 and remaining==[]and not stop_forwarded,result
 assert durable.exists(),'helper produced no durable checkpoint'
 return durable,wrapper

result=dict(status='proof_only_retry_not_completed',package_sha256=sha(P),automatic_retry_performed=False,acceptance_promotion_performed=False)
try:
 pr,pw=run_helper(stage,[sys.executable,q['runner'],'--proposal-sha256',sha(plan['new_proposal']['path']),'--run-reviewed'])
 proof=load(pr)
 assert proof['status']=='native_promise_protocol_proof_ready_pending_independent_review'and proof['child_actual_exit_verified']and proof['new_parent_retained']and proof['closed_exports']==21 and proof['source_axioms']==3
 result.update(status='one_proof_returned_success_pending_independent_endpoint_review',receipt=pin(pr),wrapper=pin(pw),new_parent_identity=proof['new_parent_identity'],independent_acceptance_not_performed=True)
except BaseException:result.update(status='proof_only_retry_stopped_no_retry',exception=traceback.format_exc())
finally:
 closing=True
 result['stage_evidence']=dict(wrapper=pin(stage['wrapper'])if Path(stage['wrapper']).exists()else None,receipt=pin(stage['receipt'])if Path(stage['receipt']).exists()else None)
 put(package['result'],result)
print(json.dumps(dict(status=result['status'],result=package['result'],sha256=sha(package['result']))),flush=True)
raise SystemExit(0 if result['status']=='one_proof_returned_success_pending_independent_endpoint_review'else 1)
