#!/usr/bin/env python3
"""Read-only source/hash review of the two-line explicit-binder repair."""
from pathlib import Path
import datetime, hashlib, json, re, sys
ROOT=Path(__file__).resolve().parents[3];C=ROOT/'verification/cloud';E=C/'evidence/x64-decline-unified-repair-v2'
sys.path.insert(0,str(C));import rocq_dependencies as dep
def need(x,msg):
    if not x:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
inputs={}
def pin(p,h):
    need(sha(p)==h,'changed input '+str(p));inputs[str(p)]=h
pin(E/'source-preparation.json','853bb5850c78c42cd5974eae6aff7c2acdf2a8d21a5d789cc724cb6669898464')
p=read(E/'source-preparation.json')
for path,h in p['files_sha256'].items():pin(ROOT/path,h)
before=read(E/'before-manifest.json')
for path,row in before.items():
    pin(ROOT/row['snapshot'],row['sha256'])
    if path!='rocq/X64DeclineUnified.v':pin(ROOT/path,row['sha256'])
old=(E/'before-X64DeclineUnified.v').read_text();new=(ROOT/'rocq/X64DeclineUnified.v').read_text()
need(old.replace('destruct ReadOnlyInstruction; intro Next.','destruct ReadOnlyInstruction as [r z|r t|cc target|]; intro Next.').replace('test condition (status d)','test cc (status d)')==new,'unexpected source change')
erase=lambda x:re.sub(r'(?s)\bProof\..*?\bQed\.','<PROOF>',x)
need(erase(old)==erase(new),'nonproof bytes differ')
old_proofs=re.findall(r'(?s)\bProof\..*?\bQed\.',old);new_proofs=re.findall(r'(?s)\bProof\..*?\bQed\.',new)
need(len(old_proofs)==len(new_proofs)==22,'proof count')
need([i+1 for i,(a,b) in enumerate(zip(old_proofs,new_proofs)) if a!=b]==[14],'unexpected proof body changed')
plan=read(C/'x64-decline-unified-linux-dependencies-v2.json');pins=read(C/'x64-decline-unified-linux-source-pins-v2.json')
old_plan=read(C/'x64-decline-unified-linux-dependencies-v1.json');old_pins=read(C/'x64-decline-unified-linux-source-pins-v1.json')
need(plan==dep.plan(['X64DeclineUnified']),'regenerated plan differs')
need(len(plan['modules'])==8 and sum(len(r['imports']) for r in plan['modules'].values())==21,'closure counts')
old_plan['modules']['X64DeclineUnified']['sha256']=p['repair']['new_sha256'];old_pins['X64DeclineUnified']=p['repair']['new_sha256']
need(plan==old_plan and pins==old_pins,'other source/plan/pin changed')
need(pins=={n:r['sha256'] for n,r in plan['modules'].items()},'complete pins')
for n,row in plan['modules'].items():pin(ROOT/row['path'],row['sha256'])
proposal=read(C/'x64-decline-unified-source-plan-v2.json')
need(proposal['origin_result_sha256']=='a27fb2d04db2dccdde0c60ffd0783d3e7e79a8a035ba05a81c292594f3fdc02f','origin result changed')
need(proposal['origin_identity_sha256']=='0a0fabf698e98a88fd091eb65f975ec2b0b26f6cb7a99ff4034ac724cf264ca8','origin identity changed')
need(proposal['driver_sha256']=='d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa','driver changed')
failure=ROOT/p['failure']['archive'];pin(failure,p['failure']['archive_sha256']);pin(failure.with_name('archive-review.json'),p['failure']['archive_review_sha256'])
archive_review=read(failure.with_name('archive-review.json'))
staged=Path('/workspace/.proof-native/linux-x64-decline-unified-v1/X64DeclineUnified.v')
pin(staged,p['repair']['old_sha256'])
for path,h in inputs.items():need(sha(path)==h,'changed during review '+path)
report={
 'schema':1,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'/root/obligation_audit',
 'status':'two_line_binder_repair_and_eight_source_map_cleared_pending_root_scheduled_replay',
 'review_script_sha256':sha(__file__),'source_sha256':p['repair']['new_sha256'],'old_source_sha256':p['repair']['old_sha256'],
 'source_plan_sha256':sha(C/'x64-decline-unified-source-plan-v2.json'),'dependency_plan_sha256':sha(C/'x64-decline-unified-linux-dependencies-v2.json'),
 'source_pins_sha256':sha(C/'x64-decline-unified-linux-source-pins-v2.json'),'inputs_sha256':inputs,
 'all22_statements_and_nonproof_bytes_unchanged':True,'only_proof14_changed':True,'all_other_seven_source_rows_unchanged':True,
 'module_count':8,'import_edges':21,
 'diagnosis':'The automatic JumpIf condition binder was named condition0, while test condition accidentally denoted the condition type. Explicit constructor binders name the branch condition cc and use test cc. All four ReadOnly cases and their original frame goals remain; no semantic premise or endpoint changes.',
 'preservation':'Original v1 maps/review/scope and failed staged source retain their original hashes; failed whole-build archive and its independent review hashes match.',
 'replay_scope':'Only original full artifact54 may be the origin. Six closed unchanged prerequisites may be considered for strict reuse; unchanged Bytes2561 and repaired Unified7f66 must compile fresh, then whole8 recursive kernel and actual correspondence audit. Failed extension is not a reuse origin.',
 'limits':['No compiler, coqdep, kernel, native process or proof lock used by reviewer.','Only observed binder mismatch repaired; later unexecuted tactics may still fail.','Current-memory byte fetch/read-only decline remains bounded modeled scope; no hardware/ELF loader/full checker or full-port claim.'],
 'proof_tools_launched':False,'proof_lock_acquired':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=C/'x64-decline-unified-repair-independent-source-review-v2.json'
with out.open('x') as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'review':str(out),'sha256':sha(out),'source_sha256':p['repair']['new_sha256']}))
