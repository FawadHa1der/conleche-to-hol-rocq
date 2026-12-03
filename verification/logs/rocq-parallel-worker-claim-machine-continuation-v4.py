"""One bounded continuation invocation; strict compiler monitor unchanged.
Proof-body edits only. No automatic retry, accepted recording, or kernel run.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,re,subprocess,sys,time,copy
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def mask(s):
 out=list(s);i=0
 while i<len(s):
  start=i
  if s.startswith('(*',i):
   depth=1;i+=2
   while depth:
    assert i<len(s)
    if s.startswith('(*',i):depth+=1;i+=2
    elif s.startswith('*)',i):depth-=1;i+=2
    else:i+=1
  elif s[i]=='"':
   i+=1
   while True:
    assert i<len(s)
    if s[i]=='"':
     if i+1<len(s) and s[i+1]=='"':i+=2
     else:i+=1;break
    else:i+=1
  else:i+=1;continue
  for j in range(start,i):
   if s[j]!='\n':out[j]=' '
 return ''.join(out)
def skeleton(text,count):
 code=mask(text);ranges=list(re.finditer(r'\bProof\.(.*?)\bQed\.',code,re.S));out=[];start=0
 assert len(ranges)==count and code.count('Proof.')==code.count('Qed.')==count
 for match in ranges:
  a,b=match.span(1);out.append(text[start:a]);out.append('<PROOF-BODY>');start=b
 out.append(text[start:]);return ''.join(out)
ap=argparse.ArgumentParser();ap.add_argument('--run-reviewed',action='store_true');ap.add_argument('--attempt',type=int,required=True);a=ap.parse_args();assert a.run_reviewed
Q=L/(S+'-continuation-proposal-v4.json');assert sha(Q)=='2feadd319b2efedbcfaf231404c695eb1749e4efc0974c123a8923dcc0ef8a42';q=json.loads(Q.read_text())
assert q['attempt_count_total_maximum']==13 and q['prior_attempts_already_consumed']==9 and q['additional_invocations_maximum']==4 and 10<=a.attempt<=13
P=Path(q['baseline_firstcheck_proposal']);assert sha(P)==q['baseline_firstcheck_proposal_sha256']=='4aa6ee91a7f042ffc4518970fc4dbe13b1ddc7da3c79294dbb39f6dfe60c86ad';p=json.loads(P.read_text())
assert sha(q['baseline_wrapper'])==q['baseline_wrapper_sha256']=='1bbe1259a444cf56afef4fd9135dbd93366696ebc81cd9b3da938fe53ca5ef32'
assert p['sources']==q['sources'] and p['new_modules']==q['source_order'] and p['guard_policy']==q['guards']
for path,h in q['preserved_evidence'].items():assert sha(path)==h,path
prior_attempts={};passed={}
for attempt in range(1,a.attempt):
 receipt_path=L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json');f=json.loads(receipt_path.read_text())
 assert f['helper_exited_and_reaped'] and f['helper_exit_code']!=0,('prior terminal failure required; stop after success',attempt)
 text=Path(f['log']).read_text() if 'log'in f else(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text()
 assert sha(L/(S+f'-firstcheck-attempt{attempt}.log'))==f['log_sha256']
 assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text,('prior guard violation forbids retry',attempt)
 if attempt>1:
  expected_proposal=q['prior_continuation_proposal_sha256'] if attempt<=5 else q['previous_v2_proposal_sha256'] if attempt==6 else q['previous_v3_proposal_sha256'] if attempt<=9 else sha(Q)
  expected_helper=q['prior_continuation_helper_sha256'] if attempt<=5 else q['previous_v2_helper_sha256'] if attempt==6 else q['previous_v3_helper_sha256'] if attempt<=9 else sha(__file__)
  assert f['continuation_proposal_sha256']==expected_proposal and f['continuation_helper_sha256']==expected_helper
  for snapshot_path,h in f['source_snapshots'].items():assert sha(snapshot_path)==h,snapshot_path
 for name in f['passed_modules']:
  assert name in q['source_order']and name not in passed,('no repeated passed compile',name)
  passed[name]={'source_sha256':f['outputs'][name]['.v'],'object_sha256':f['outputs'][name]['.vo']}
 prior_attempts[str(attempt)]={'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path),'log_sha256':f['log_sha256']}
assert len(passed)<len(q['source_order'])
for name,pair in q['frozen_seven_passed_pairs'].items():assert passed.get(name)==pair,('frozen passed pair changed',name)
current={}
for name,row in q['sources'].items():
 text=Path(row['path']).read_text();baseline_text=row['source_text']
 annotation=q['approved_definition_annotation']
 if name==annotation['module']:
  assert baseline_text.count(annotation['old'])==1
  baseline_text=baseline_text.replace(annotation['old'],annotation['new'])
 assert skeleton(text,len(row['planned_theorems']))==skeleton(baseline_text,len(row['planned_theorems'])),('outside proof or approved annotation edit',name)
 code=mask(text);assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit|Parameter|Abort|Defined|Save)\b',code)
 if a.attempt==10:assert sha(row['path'])==q['initial_repair_sources'][name]
 current[name]={**row,'sha256':sha(row['path']),'source_text':text}
 if name in passed:assert current[name]['sha256']==passed[name]['source_sha256'],('passed source changed',name)
 else:assert not(W/'.proof-native/build'/(name+'.vo')).exists(),('unrecorded VO',name)
p['new_modules']=[name for name in q['source_order']if name not in passed]
assert p['new_modules']and set(p['new_modules'])<=set(q['only_remaining_modules'])
p['sources']={name:current[name]for name in p['new_modules']}
p['retained_local_pairs']={**p['retained_local_pairs'],**passed}
p['preserved_evidence']={**p['preserved_evidence'],**q['preserved_evidence']}
for key,suffix in [('log','.log'),('receipt','-checkpoint.json'),('stdoutstderr','-stdoutstderr.log')]:p[key]=str(L/(S+f'-firstcheck-attempt{a.attempt}'+suffix))
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
prior=R/p['prior_checkpoint'];assert sha(prior)==p['prior_checkpoint_sha256']=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0'
builder=Path(p['strict_builder']);assert sha(builder)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert sha(p['source_proposal'])==p['source_proposal_sha256'] and sha(p['source_fidelity_review'])==p['source_fidelity_review_sha256']
assert p['guard_policy']==dict(per_compiler_seconds=300,compiler_rss_kib=12582912,system_memory_free_percentage_floor=20,actual_free_kib_admission_floor=None,OCAMLRUNPARAM='o=1')
assert sha(sys.executable)==p['python_executable']['sha256']
for path,digest in p['preserved_evidence'].items():assert sha(path)==digest,path
for path,digest in p['selected_compiler_runtime_sha256'].items():assert sha(path)==digest,path
assert sha(p['native_provenance'])==p['native_provenance_sha256']
import os
for key,value in p['inherited_relevant_variables_expected'].items():assert os.environ.get(key)==value,key
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256'] and Path(row['path']).read_text()==row['source_text']
 assert not(W/'.proof-native/build'/(name+'.vo')).exists(),('existing output requires separately reviewed admission',name)
def verify_retained():
 for name,row in p['retained_local_pairs'].items():
  assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==row[key],(name,ext)
verify_retained()
log=Path(p['log']);receipt=Path(p['receipt']);assert not log.exists()and not receipt.exists()
vm=subprocess.check_output(['/usr/bin/vm_stat'],text=True);pressure=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True)
page=int(re.search(r'page size of (\d+) bytes',vm).group(1));free=int(re.search(r'Pages free:\s+(\d+)',vm).group(1))*page//1024
percent=int(re.search(r'free percentage:\s+(\d+)',pressure).group(1))
d=dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal_sha256=sha(P),builder_sha256=sha(builder),prior_checkpoint_sha256=sha(prior),actual_free_kib_before=free,memory_free_percentage_before=percent,raw_vm_stat=vm,raw_memory_pressure=pressure,prelaunch_free_floor_kib=None,guard_policy=p['guard_policy'],no_Docker_or_HOL_parent_action=True,full_port_complete=False,independent_kernel_audit_required=True)
d.update(continuation_proposal_sha256=sha(Q),continuation_helper_sha256=sha(__file__),attempt=a.attempt,attempt_count_total_maximum=13,prior_attempts=prior_attempts,current_source_hashes={name:row['sha256']for name,row in current.items()},source_snapshots={},log=p['log'])
for name,row in current.items():
 snapshot=L/(S+f'-attempt{a.attempt}-'+name+'.v');assert not snapshot.exists();snapshot.write_text(row['source_text']);d['source_snapshots'][str(snapshot)]=sha(snapshot)

if percent<20:
 d['status']='prelaunch_percentage_guard_stop_no_compiler_started';receipt.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d));sys.exit(1)
command=[sys.executable]+p['command'][1:];assert command[1]==str(builder)
d['command']=command;start=time.monotonic();child=subprocess.run(command,cwd=W)
d['helper_exit_code']=child.returncode;d['seconds']=round(time.monotonic()-start,2);d['helper_exited_and_reaped']=True
d['log_sha256']=sha(log)if log.exists()else None
d['status']='firstchecks_passed_pending_independent_kernel'if child.returncode==0 else'firstchecks_stopped_preserve_failure_no_automatic_retry'
for row in p['sources'].values():assert sha(row['path'])==row['sha256']
d['sources_unchanged']=True;d['strict_builder_unchanged_after']=sha(builder)==p['strict_builder_sha256'];assert d['strict_builder_unchanged_after']
verify_retained()
d['retained_local_pairs_verified']=p['retained_local_pairs']
d['passed_modules']=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT 0 ',log.read_text(),re.M|re.S)if log.exists()else[]
d['outputs']={}
for name in p['new_modules']:
 d['outputs'][name]={ext:sha(q)for ext in ['.v','.vo']if(q:=W/'.proof-native/build'/(name+ext)).is_file()}
if child.returncode==0:assert d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())
receipt.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d,indent=2),flush=True);sys.exit(child.returncode)
