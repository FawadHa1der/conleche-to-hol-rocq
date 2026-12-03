"""One reviewed source compile, three controls, then one proof. No retries.
Existing guarded builders/runner own all compiler/proof monitors and cleanup.
This coordinator only serializes them, authenticates measured artifacts, and archives.
"""
from pathlib import Path
import argparse,hashlib,importlib.util,json,os,signal,subprocess,sys,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def put(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2);f.write('\n')
def pin(p):return dict(path=str(p),sha256=sha(p))
ap=argparse.ArgumentParser();ap.add_argument('--recipe-sha256',required=True);ap.add_argument('--run-reviewed',action='store_true');args=ap.parse_args()
P=L/'hol-native-promise-protocol-drive-history-recipe-v1.json';assert sha(P)==args.recipe_sha256;recipe=load(P)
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
   with durable.open('xb')as out:out.write(raw.read_bytes())
   result.update(raw_checkpoint=str(raw),raw_checkpoint_sha256=sha(raw),durable_checkpoint=str(durable),durable_checkpoint_sha256=sha(durable))
   if stage['name']=='proof':
    result['archived_raw_files']=[]
    for name in ['target.log','request.txt','child-identity.txt','export-ledger.json']:
     f=raw.parent/name
     if f.exists():
      dest=L/('hol-native-promise-protocol-proof-attempt10-'+name)
      with dest.open('xb')as out:out.write(f.read_bytes())
      result['archived_raw_files'].append(dict(path=str(dest),sha256=sha(dest),original=str(f)))
  else:result['raw_checkpoint_absent']=True
  put(wrapper,result);closing=False
 print(json.dumps(dict(stage=stage['name'],helper_exit_code=result['helper_exit_code'],helper_reaped=result['helper_reaped'],wrapper=str(wrapper),wrapper_sha256=sha(wrapper))),flush=True)
 assert err is None and group_error is None and result['helper_exit_code']==0 and remaining==[]and not stop_forwarded,result
 assert durable.exists(),'helper produced no durable checkpoint'
 return durable,wrapper

def additions(*paths):
 out={}
 for p in paths:
  p=Path(p);out[str(p)]=sha(p)
  if p.name.endswith('checkpoint.json'):
   cp=load(p)
   for f,h in cp.get('artifacts',{}).items():assert sha(f)==h;out[f]=h
 return out

def materialize(templatepath,destination,allowed,updates,extra):
 template=load(templatepath);actual=json.loads(json.dumps(template));actual.update(updates)
 for f,h in extra.items():
  if f in actual['additional_pins']:assert actual['additional_pins'][f]==h
  actual['additional_pins'][f]=h
 assert v.derivative(template,actual,allowed,extra)
 put(destination,actual)
 assert load(destination)==actual
 return actual

result=dict(status='recipe_not_completed',recipe_sha256=sha(P),stages=[],automatic_retry_performed=False,acceptance_promotion_performed=False)
try:
 # This read-only gate authenticates all fixed source/control/template bytes,
 # all14 retained parents/nine complete failures, and unused exclusive paths.
 initial=v.static(recipe,live=True);put(recipe['initial_review'],initial)
 i,s,c,p=v.inputs(recipe);stages=recipe['stages']
 sr,sw=run_helper(stages[0],[sys.executable,s['builder'],'--proposal-sha256',i['source_proposal']['sha256'],'--build-reviewed'])
 result['stages'].append(dict(name='source',receipt=pin(sr),wrapper=pin(sw)))
 sa=v.source_actual(recipe,sr,sw);put(recipe['source_artifact_review'],sa)
 common=dict(recipe['files']);common[str(P)]=sha(P)
 control_extra=dict(common);control_extra.update(additions(sr,sw,recipe['source_artifact_review'],stages[0]['stdoutstderr']))
 cq=materialize(i['controls_template']['path'],i['future_control_proposal'],i['controls_allowed_actual_fields'],dict(actual_source_receipt=pin(sr)),control_extra)
 assert cq['actual_source_receipt']==pin(sr)
 cr,cw=run_helper(stages[1],[sys.executable,cq['builder'],'--proposal-sha256',sha(i['future_control_proposal']),'--build-reviewed'])
 result['stages'].append(dict(name='controls',receipt=pin(cr),wrapper=pin(cw)))
 ca=v.controls_actual(recipe,sr,cr,cw);put(recipe['controls_artifact_review'],ca)
 proof_extra=dict(control_extra);proof_extra.update(additions(cr,cw,i['future_control_proposal'],recipe['controls_artifact_review'],stages[1]['stdoutstderr']))
 pq=materialize(i['proof_template']['path'],i['future_proof_proposal'],i['proof_allowed_actual_fields'],{},proof_extra)
 # Final proof gate repeats actual source/control CRC/global checks, exact
 # current14 boundary and fixed complete request before the original runner.
 v.source_actual(recipe,sr,sw);v.controls_actual(recipe,sr,cr,cw)
 boundary=subprocess.run([sys.executable,pq['overrides']['queue_boundary_verifier']],capture_output=True,text=True,timeout=180)
 put(recipe['preproof_boundary'],dict(exit_code=boundary.returncode,stdout=boundary.stdout,stderr=boundary.stderr))
 assert boundary.returncode==0,(boundary.stdout,boundary.stderr)
 b=json.loads(boundary.stdout);assert b['baseline_units']==429 and b['source_axioms']==3 and b['native_count']==14 and b['linux_terminal_count']==48 and len(b['failed_promise_boundaries'])==9
 assert b['preservation_report_sha256']=='00f2358ab1aa525e270348e5b7a3233510db420b462134afc2e9c0a54ec029ee'
 put(recipe['materialization_report'],dict(status='actual_fields_only_templates_verified_before_one_proof',source_receipt=pin(sr),controls_receipt=pin(cr),generated_controls_proposal=pin(i['future_control_proposal']),generated_proof_proposal=pin(i['future_proof_proposal']),source_review=pin(recipe['source_artifact_review']),controls_review=pin(recipe['controls_artifact_review']),proof_limits=pq['limits'],no_proof_run_yet=True))
 pr,pw=run_helper(stages[2],[sys.executable,pq['runner'],'--proposal-sha256',sha(i['future_proof_proposal']),'--run-reviewed'])
 result['stages'].append(dict(name='proof',receipt=pin(pr),wrapper=pin(pw)))
 proof=load(pr);assert proof['status']=='native_promise_protocol_proof_ready_pending_independent_review'and proof['child_actual_exit_verified']and proof['new_parent_retained']and proof['closed_exports']==21 and proof['source_axioms']==3
 result.update(status='one_proof_returned_success_pending_independent_endpoint_review',new_parent_identity=proof['new_parent_identity'],independent_acceptance_not_performed=True)
except BaseException:
 result.update(status='recipe_stopped_no_retry',exception=traceback.format_exc())
finally:
 closing=True
 # Stage wrappers/raw receipts remain authoritative even if an intermediate
 # artifact check stopped before the corresponding journal entry was appended.
 result['stage_evidence']=[dict(name=x['name'],wrapper=pin(x['wrapper'])if Path(x['wrapper']).exists()else None,receipt=pin(x['receipt'])if Path(x['receipt']).exists()else None)for x in recipe['stages']]
 put(recipe['result'],result)
print(json.dumps(dict(status=result['status'],result=recipe['result'],sha256=sha(recipe['result']))),flush=True)
raise SystemExit(0 if result['status']=='one_proof_returned_success_pending_independent_endpoint_review'else 1)
