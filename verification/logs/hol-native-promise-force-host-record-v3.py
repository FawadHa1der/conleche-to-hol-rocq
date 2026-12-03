"""Record only the independently checked force11 package. No Git or runtime actions."""
from pathlib import Path
import argparse,copy,datetime,hashlib,json,stat
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');L=R/'verification/logs'
def data(p):
 p=Path(p);assert stat.S_ISREG(p.lstat().st_mode),p;return p.read_bytes()
def sha(p):return hashlib.sha256(data(p)).hexdigest()
def load(p):return json.loads(data(p))
def pin(p,h):assert sha(p)==h,p
ap=argparse.ArgumentParser();ap.add_argument('--apply',action='store_true');ap.add_argument('--output',required=True);a=ap.parse_args()
out=Path(a.output);assert not out.exists(),out
P=L/'hol-native-promise-force-save-package-v1.json';pin(P,'8fe7bcbaf28548682b47e329dd2abf4711f8fec99f985ed65f2de3b318e93d87');p=load(P)
Q=Path(p['proposal']['path']);pin(Q,p['proposal']['sha256']);q=load(Q)
B=Path(q['prior_proposal']['path']);pin(B,q['prior_proposal']['sha256']);b=load(B)
assert p['required_prior_head']==q['required_prior_head']==b['required_prior_head']=='e982c3865a376f35ee8305d27b1e466278c17f9f'
paths={x['path']:x['sha256']for x in b['files']+q['additive_files']};assert len(paths)==504
root=Path('/tmp/hol-native-promise-force-save-proposal-root-review-v1.json');pin(root,'a0cc37bc82e16567d528cd3d2a43301ec513c2de9442d2b1b3e2639e4ce52b71')
assert data(root)==data(p['agent_report']['path'])
rootcopy=L/'hol-native-promise-force-root-save-proposal-review-v1.json';assert not rootcopy.exists(),rootcopy
prior_helper=L/'hol-native-promise-force-host-record-v1.py';pin(prior_helper,'7f14c20b0bba79486e129c9dc28bfb7fcd10158eee9c4be86302f3a0497c668b')
prior_helper2=L/'hol-native-promise-force-host-record-v2.py';pin(prior_helper2,'068890a0a82b1aa7cbb49ead5f22f21988a6e2d6e9c1d49879121df0965e4cb3')
for f in [P,Q,Path(p['agent_report']['path']),prior_helper,prior_helper2,Path(__file__).resolve()]:paths[str(f.relative_to(R))]=sha(f)
paths[str(rootcopy.relative_to(R))]=sha(root)
assert len(paths)==511
for name,h in paths.items():
 f=R/name
 assert f.suffix not in ['.cmo','.cmi','.vo','.vok','.vos'] and f.name not in ['queue','ack','active.pid'],f
 if f!=rootcopy:pin(f,h)
for k in ['endpoint_root_report','resource_addendum','proposed_record']:pin(q[k]['path'],q[k]['sha256'])
assert q['endpoint_root_report']['sha256']=='a2b8562f4c98d285310270227bf84df0b5c22eff47bb1a77abe37f9ece26f246'
assert q['resource_addendum']['sha256']=='d73fb8de3ed7006be37cc33ad4747e6c3845aea4be163917e1edeaa01c6e0768'
rec=load(q['proposed_record']['path']);assert not rec['root_review_required'] and not rec['full_port_complete']
results_path=R/'verification/RESULTS.json';status_path=R/'verification/STATUS.md'
pin(results_path,'606430c955a4fb9929a42d6770552bfb2daca7c9830505188beaf524065da162');pin(status_path,'4c001442da966b5801e370a06767cdcf7a5732c937e14ad772990422aa6ed684')
old=load(results_path);assert old['full_port_complete'] is False
assert old['current_checked_boundaries']['rocq_main']=='logs/rocq-parallel-selected-record-call-closure-checkpoint.json'
assert old['current_checked_boundaries']['x64_literal_checker']=='x64/checker-install-return-records-checkpoint.json'
assert load(R/'verification'/old['current_checked_boundaries']['rocq_main'])['module_count']==4432
x64=load(R/'verification'/old['current_checked_boundaries']['x64_literal_checker']);assert x64['dependency_count']==5541 and len(x64['target_modules'])==8 and x64['imported_module_count']==0
allold={}
for key in ['latest_source_sha256','latest_hol_source_sha256']:
 for name,h in old[key].items():
  if name in allold:assert allold[name]==h,name
  allold[name]=h
for name,h in allold.items():pin(R/name,h)
new=copy.deepcopy(old);key=rec['suggested_key'];assert key=='hol_native_promise_force'
assert key not in new['latest_checks'] and key not in new['current_checked_boundaries']
for bucket in ['latest_source_sha256','latest_hol_source_sha256']:
 for name,h in paths.items():
  if name in new[bucket]:assert new[bucket][name]==h,name
 new[bucket].update(paths)
new['latest_checks'][key]={**rec['suggested_latest_check'],'accepted_source':rec['accepted_source_candidate'],'compiled_module':rec['compiled_module'],'closed_exports':11};new['current_checked_boundaries'][key]=rec['suggested_latest_check']['manifest']
new['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
# Exact semantic rollback proves every pre-existing result/boundary and hash remains unchanged.
rollback=copy.deepcopy(new);rollback['recorded_utc']=old['recorded_utc']
del rollback['latest_checks'][key];del rollback['current_checked_boundaries'][key]
for bucket in ['latest_source_sha256','latest_hol_source_sha256']:rollback[bucket]=old[bucket]
assert rollback==old
status=data(status_path).decode();marker='## Remaining completion boundaries\n';assert status.count(marker)==1 and 'HOL force trace:' not in status
paragraph=('HOL force trace: 11 closed theorem exports passed actual proof execution and independent root endpoint review in 7.348 seconds, with a sampled peak of 60,816 KiB. '
 'The force source startup admission alone changed from 6 GiB to 3 GiB; controls use 3 GiB and proofs 4 GiB. The 1 GiB new-process-group cap, 2 GiB live free reserve, 20% threshold and 30/180-second compile/proof deadlines are unchanged. Sampling is not a hard OS reservation, and the startup change is not an actual RSS-saving claim. '
 +rec['suggested_latest_check']['scope']+' The executed module is Source_actual_promise_force, compiled from hol-light/source_actual_promise_force_abandoned_direct.ml (SHA256 74465b7a7a73a4406ae29715af0352419209dc2382394ea6e1a7484cce99bbdf); other indexed source variants are preserved history or drafts. Sixteen native parents are retained; 48 Linux identities remain terminal historical. Four failed force requests, the separate source no-launch stop and the unused lower-memory candidate are preserved. The three-theorem cache-composition draft remains uncompiled. '
 'Evidence: `logs/hol-native-promise-force-root-endpoint-review.json`; resource policy: `logs/proof-memory-hol-source-admission-20261203.json`.\n\n')
historical_old='Source compilation still requires 6 GiB at launch and controls require 3 GiB.'
historical_new='At that checkpoint, source compilation required 6 GiB at launch and controls required 3 GiB.'
assert status.count(historical_old)==1 and historical_new not in status
newstatus=status.replace(historical_old,historical_new,1).replace(marker,paragraph+marker,1)
assert newstatus.replace(paragraph,'',1).replace(historical_new,historical_old,1)==status
resultbytes=(json.dumps(new,indent=2)+'\n').encode();statusbytes=newstatus.encode()
expected={**paths,'verification/RESULTS.json':hashlib.sha256(resultbytes).hexdigest(),'verification/STATUS.md':hashlib.sha256(statusbytes).hexdigest()};assert len(expected)==513
report=dict(status='applied_record_only_no_Git'if a.apply else'validated_recording_only_no_shared_writes',required_prior_head=p['required_prior_head'],head_not_read_or_changed=True,package_sha256=sha(P),old_global_and_HOL_pins_checked=len(allold),exact_stage_paths=sorted(expected),exact_stage_sha256=expected,stage_path_count=len(expected),root_endpoint_sha256=q['endpoint_root_report']['sha256'],root_save_review_sha256=sha(root),preserved_main_modules=4432,preserved_x64_modules=5549,full_port_complete=False,cache_source_uncompiled=True,Git_compiler_proof_parent_actions=0)
if a.apply:
 # All checks and intended output bytes were completed before these three writes.
 rootcopy.write_bytes(data(root));results_path.write_bytes(resultbytes);status_path.write_bytes(statusbytes)
 for name,h in expected.items():pin(R/name,h)
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in ['exact_stage_paths','exact_stage_sha256']},indent=2))
