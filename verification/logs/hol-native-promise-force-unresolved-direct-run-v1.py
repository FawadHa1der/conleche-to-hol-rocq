"""One repaired source, three reviewed controls, then one force proof; no retries.
Existing guarded builders/runner own all compiler/proof monitors and cleanup.
This coordinator only serializes them, authenticates measured artifacts, and archives.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,os,signal,stat,subprocess,sys,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def put(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2);f.write('\n')
def pin(p):return dict(path=str(p),sha256=sha(p))
ap=argparse.ArgumentParser();ap.add_argument('--recipe-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');args=ap.parse_args()
P=L/'hol-native-promise-force-unresolved-direct-recipe-v1.json';assert sha(P)==args.recipe_sha256;recipe=load(P)
assert sha(__file__)==recipe['orchestrator']['sha256']
V=Path(recipe['validator']['path']);assert sha(V)==recipe['validator']['sha256'];spec=importlib.util.spec_from_file_location('recipe_validator',V);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
assert args.run_reviewed,'execution requires explicit root-reviewed recipe grant'
closing=False
def interrupted(signum,frame):
 if not closing:raise RuntimeError('recipe interrupted '+str(signum))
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
   assert stat.S_ISREG(raw.lstat().st_mode)
   with durable.open('xb')as out:out.write(raw.read_bytes())
   result.update(raw_checkpoint=str(raw),raw_checkpoint_sha256=sha(raw),durable_checkpoint=str(durable),durable_checkpoint_sha256=sha(durable))
   if stage['name']=='proof':
    result['archived_raw_files']=[]
    for name in ['target.log','request.txt','child-identity.txt','export-ledger.json']:
     f=raw.parent/name
     if f.exists():
      assert stat.S_ISREG(f.lstat().st_mode)
      dest=L/('hol-native-promise-force-proof-attempt4-'+name)
      with dest.open('xb')as out:out.write(f.read_bytes())
      result['archived_raw_files'].append(dict(path=str(dest),sha256=sha(dest),original=str(f)))
  else:result['raw_checkpoint_absent']=True
  put(wrapper,result);closing=False
 print(json.dumps(dict(stage=stage['name'],helper_exit_code=result['helper_exit_code'],helper_reaped=result['helper_reaped'],wrapper=str(wrapper),wrapper_sha256=sha(wrapper))),flush=True)
 assert err is None and group_error is None and result['helper_exit_code']==0 and remaining==[]and not stop_forwarded,result
 assert durable.exists(),'helper produced no durable checkpoint'
 return durable,wrapper

def additions(*paths):
 result={}
 for path in paths:
  path=Path(path);assert stat.S_ISREG(path.lstat().st_mode);result[str(path)]=sha(path)
  if path.name.endswith('checkpoint.json'):
   for f,h in load(path).get('artifacts',{}).items():
    assert stat.S_ISREG(Path(f).lstat().st_mode)and sha(f)==h;result[f]=h
 return result

result=dict(status='recipe_not_completed',recipe_sha256=sha(P),stages=[],automatic_retry_performed=False,acceptance_promotion_performed=False,source_compile_count=0)
try:
 initial=v.static(recipe,live=True);put(recipe['initial_review'],initial)
 plan,c,p=v.inputs(recipe);sq=load(plan['source_proposal']['path']);stages=recipe['stages']
 sr,sw=run_helper(stages[0],[sys.executable,sq['builder'],'--proposal-sha256',plan['source_proposal']['sha256'],'--build-reviewed'])
 result['stages'].append(dict(name='source',receipt=pin(sr),wrapper=pin(sw)));result['source_compile_count']=1
 sa=v.source_actual(recipe,live=True);put(recipe['source_artifact_review'],sa)
 source_extra=dict(recipe['files']);source_extra[str(P)]=sha(P)
 source_extra.update(additions(sr,sw,stages[0]['stdoutstderr'],recipe['source_artifact_review']))
 actualc=json.loads(json.dumps(c));actualc['actual_source_receipt']['sha256']=sha(sr)
 for f,h in source_extra.items():
  if f in actualc['additional_pins']:assert actualc['additional_pins'][f]==h
  actualc['additional_pins'][f]=h
 assert v.controls_derivative(c,actualc,sr,source_extra)
 put(recipe['future_controls_proposal'],actualc)
 put(recipe['source_materialization_report'],dict(status='measured_source_ABI_validated_before_controls',source_receipt=pin(sr),source_review=pin(recipe['source_artifact_review']),generated_controls_proposal=pin(recipe['future_controls_proposal']),controls_limits=actualc['limits'],no_initializer_run=True))
 cr,cw=run_helper(stages[1],[sys.executable,actualc['builder'],'--proposal-sha256',sha(recipe['future_controls_proposal']),'--build-reviewed'])
 result['stages'].append(dict(name='controls',receipt=pin(cr),wrapper=pin(cw)))
 ca=v.controls_actual(recipe,cr,cw);put(recipe['controls_artifact_review'],ca)
 extra=dict(source_extra)
 extra.update(additions(cr,cw,stages[1]['stdoutstderr'],recipe['controls_artifact_review'],recipe['future_controls_proposal'],recipe['source_materialization_report']))
 actual=json.loads(json.dumps(p))
 for f,h in extra.items():
  if f in actual['additional_pins']:assert actual['additional_pins'][f]==h
  actual['additional_pins'][f]=h
 assert v.additions_allowed(p,actual,extra)
 put(recipe['future_proof_proposal'],actual)
 v.source_actual(recipe,live=False);v.controls_actual(recipe,cr,cw)
 boundary=subprocess.run([sys.executable,actual['overrides']['queue_boundary_verifier']],capture_output=True,text=True,timeout=180)
 put(recipe['preproof_boundary'],dict(exit_code=boundary.returncode,stdout=boundary.stdout,stderr=boundary.stderr))
 assert boundary.returncode==0,(boundary.stdout,boundary.stderr)
 b=json.loads(boundary.stdout);assert b['baseline_units']==433 and b['source_axioms']==3 and b['native_count']==15 and b['linux_terminal_count']==48
 assert b['preservation_report_sha256']=='068f91b4d2d960e825c60a2aa46f90d8a0b6f253d6ff35e128a6c855da34b3d0'
 put(recipe['materialization_report'],dict(status='measured_source_controls_ABI_before_one_unresolved_direct_proof',source_receipt=pin(sr),controls_receipt=pin(cr),generated_proof_proposal=pin(recipe['future_proof_proposal']),controls_review=pin(recipe['controls_artifact_review']),proof_limits=actual['limits'],no_proof_run_yet=True))
 pr,pw=run_helper(stages[2],[sys.executable,actual['runner'],'--proposal-sha256',sha(recipe['future_proof_proposal']),'--run-reviewed'])
 result['stages'].append(dict(name='proof',receipt=pin(pr),wrapper=pin(pw)))
 proof=load(pr);assert proof['status']=='native_promise_force_proof_ready_pending_independent_review'and proof['child_actual_exit_verified']and proof['new_parent_retained']and proof['closed_exports']==11 and proof['source_axioms']==3
 result.update(status='one_force_proof_returned_success_pending_independent_endpoint_review',new_parent_identity=proof['new_parent_identity'],independent_acceptance_not_performed=True)
except BaseException:result.update(status='recipe_stopped_no_retry',exception=traceback.format_exc())
finally:
 closing=True
 result['stage_evidence']=[dict(name=x['name'],wrapper=pin(x['wrapper'])if Path(x['wrapper']).exists()else None,receipt=pin(x['receipt'])if Path(x['receipt']).exists()else None)for x in recipe['stages']]
 put(recipe['result'],result)
print(json.dumps(dict(status=result['status'],result=recipe['result'],sha256=sha(recipe['result']))),flush=True)
raise SystemExit(0 if result['status']=='one_force_proof_returned_success_pending_independent_endpoint_review'else 1)
