"""Review-gated firstchecks only; the exact original strict Rocq builder is unchanged.
Not an independent kernel acceptance gate. No HOL FIFO or parent operation.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,re,subprocess,sys,time
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--run-reviewed',action='store_true');a=ap.parse_args();assert a.run_reviewed,'No firstcheck without explicit reviewed invocation'
P=L/'rocq-parallel-spawn-task-firstcheck-proposal-v2.json';assert sha(P)=='e4f9eab4fd37d0477dc364e3728a06738c2ecf9c47d23cf6f1c5962225e5c413';p=json.loads(P.read_text())
prior=R/p['prior_checkpoint'];assert sha(prior)==p['prior_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602'
builder=Path(p['strict_builder']);assert sha(builder)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
assert sha(p['source_proposal'])==p['source_proposal_sha256'] and sha(p['independent_source_review'])==p['independent_source_review_sha256']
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
  assert name not in p['new_modules']
  assert sha(row['source_path'])==sha(row['build_source_path'])==row['source_sha256']
  assert sha(row['object_path'])==row['object_sha256']
verify_retained()
log=Path(p['log']);receipt=Path(p['receipt']);assert not log.exists()and not receipt.exists()
vm=subprocess.check_output(['/usr/bin/vm_stat'],text=True);pressure=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True)
page=int(re.search(r'page size of (\d+) bytes',vm).group(1));free=int(re.search(r'Pages free:\s+(\d+)',vm).group(1))*page//1024
percent=int(re.search(r'free percentage:\s+(\d+)',pressure).group(1))
d=dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),proposal_sha256=sha(P),builder_sha256=sha(builder),prior_checkpoint_sha256=sha(prior),actual_free_kib_before=free,memory_free_percentage_before=percent,raw_vm_stat=vm,raw_memory_pressure=pressure,prelaunch_free_floor_kib=None,guard_policy=p['guard_policy'],no_Docker_or_HOL_parent_action=True,full_port_complete=False,independent_kernel_audit_required=True)
if percent<20:
 d['status']='prelaunch_percentage_guard_stop_no_compiler_started';receipt.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d));sys.exit(1)
command=[sys.executable]+p['command'][1:];assert command[1]==str(builder)
d['command']=command;start=time.monotonic();child=subprocess.run(command,cwd=W)
d['helper_exit_code']=child.returncode;d['seconds']=round(time.monotonic()-start,2);d['helper_exited_and_reaped']=True
d['log_sha256']=sha(log)if log.exists()else None
d['status']='firstchecks_passed_pending_independent_kernel'if child.returncode==0 else'firstchecks_stopped_preserve_failure_no_automatic_retry'
for row in p['sources'].values():assert sha(row['path'])==row['sha256']
d['sources_unchanged']=True;d['strict_builder_unchanged_after']=sha(builder)==p['strict_builder_sha256'];assert d['strict_builder_unchanged_after']
verify_retained();d['retained_local_pairs_verified']=p['retained_local_pairs']
d['passed_modules']=re.findall(r'^BUILD (\w+)\n(?:(?!^BUILD ).)*?^EXIT 0 ',log.read_text(),re.M|re.S)if log.exists()else[]
d['outputs']={}
for name in p['new_modules']:
 d['outputs'][name]={ext:sha(q)for ext in ['.v','.vo']if(q:=W/'.proof-native/build'/(name+ext)).is_file()}
if child.returncode==0:assert verify_retained();d['retained_local_pairs_verified']=p['retained_local_pairs']
d['passed_modules']==p['new_modules'] and all('.vo'in x for x in d['outputs'].values())
receipt.write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d,indent=2),flush=True);sys.exit(child.returncode)
