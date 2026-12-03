"""Metadata only: freeze one serial eight-source firstcheck against saved Main4432."""
from pathlib import Path
import ast,copy,hashlib,json,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-worker-claim-machine'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def put(p,v):
 assert not p.exists(),p
 p.write_text(json.dumps(v,indent=2)+'\n')
Q=L/(S+'-source-proposal-v5.json');assert sha(Q)=='ab277d6290b48817df7decad0d20b7c9e934dd1ea7e61163ce281d006c13c992';q=load(Q)
C=Path(q['saved_base']['path']);assert sha(C)=='3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0';c=load(C);assert c['module_count']==len(c['objects'])==4432
mods=q['new_source_order'];sources=q['sources'];assert len(mods)==8
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);text=(R/'rocq'/(name+'.v')).read_text()
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',text):
  for dep in block.split():visit(dep)
for name in mods:
 row=sources[name];assert sha(row['path'])==row['sha256'] and Path(row['path']).read_text()==row['source_text']
 assert sha(row['immutable_archive'])==row['sha256']==row['archive_sha256']
 assert not(N/'build'/(name+'.vo')).exists();visit(name)
assert not(seen-set(mods)-set(c['objects']))
SR=L/(S+'-source-fidelity-review-v1.json');review={
 'status':'author_source_fidelity_review_no_compiler','source_proposal':str(Q),'source_proposal_sha256':sha(Q),
 'sources':{n:x['sha256']for n,x in sources.items()},'provider_counts':{n:len(x)for n,x in q['accepted_direct_provider_tables'].items()},
 'source_binding':q['source_binding'],'limitations':q['explicit_remaining_boundaries'],
 'no_claim_that_source_proofs_have_executed':True,'root_independent_prebuild_review_required':True,
 'proof_body_count':sum(len(x['planned_theorems'])for x in sources.values()),
 'preserved_v3_v4_source_packets':[q['preserved_v3'],q['preserved_v4']],
 'actual_global_PC_provenance_scope':'One combined runtime with selected worker PCs; derived observer projection, initialized count mirrors/slots, no actor overwrite, cursor phase alignment and record/counter availability. WaitBoundary/install/Main remain terminal boundaries.',
 'guards':q['main_resource_policy'],'resource_policy_clarification':q['resource_policy_clarification']};put(SR,review)
OP=L/'rocq-parallel-selected-record-call-firstcheck-proposal-v1.json';OH=L/'rocq-parallel-selected-record-call-firstcheck-v1.py';p=copy.deepcopy(load(OP))
p.update(status='prepared_eight_worker_machine_firstchecks_only_no_launch',source_proposal=str(Q),source_proposal_sha256=sha(Q),source_fidelity_review=str(SR),source_fidelity_review_sha256=sha(SR),
 prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_modules=4432,new_modules=mods,sources=sources,
 direct_local_imports={n:x['direct_imports']for n,x in sources.items()},transitive_source_modules=len(seen),old_provider_modules=len(seen-set(mods)),missing_original_provider_modules=[],
 scope='One serial stop-on-first-failure attempt for eight cohesive source-only worker-machine units. No kernel acceptance, implicit retry, Main guard change or full-driver claim.',
 explicit_remaining_boundaries=q['explicit_remaining_boundaries'],prior_wrapper=str(OH),prior_wrapper_sha256=sha(OH),predecessor_proposal=str(OP),predecessor_proposal_sha256=sha(OP),
 runtime_checks='Exact accepted strict builder verifies4432 prior pairs and703 libraries before/after, forbids prior rebuilds and owns each compiler process group. All original guard behavior retained.',
 current_shared_HEAD_observed_by_root='e982c3865a376f35ee8305d27b1e466278c17f9f',head_not_used_as_compiler_baseline='exact_saved_4432_checkpoint_is_authoritative',
 retained_local_pairs={n:c['objects'][n]for n in list(p['retained_local_pairs'])+['SourcePromiseRecordReplyShape','SourcePromiseSelectedRecordCall']},
 metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for key,suffix in [('log','-firstcheck-attempt1.log'),('receipt','-firstcheck-attempt1-checkpoint.json'),('stdoutstderr','-firstcheck-attempt1-stdoutstderr.log')]:
 p[key]=str(L/(S+suffix));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
p['guard_policy']=q['main_resource_policy'];p['resource_policy_clarification']=q['resource_policy_clarification']
evidence={Q,SR,OP,OH,Path(__file__).resolve(),L/(S+'-source-proposal-v1.json'),Path(q['preserved_v3']['path']),Path(q['preserved_v4']['path'])}
for row in sources.values():evidence.add(Path(row['immutable_archive']))
for packet in ['v3','v4']:
 z=load(L/(S+'-source-proposal-'+packet+'.json'))
 if packet=='v3':
  evidence.update(Path(x['path'])for x in z['preserved_intermediate_source_snapshots']+z['exact_source_diffs'])
  evidence.update(Path(x['immutable_archive']['path'])for x in z['sources'].values())
 else:evidence.add(Path(z['immutable_archive']['path']))
# Preserve the historical void-verifier wrapper failure; it is not reproduced.
for name in ['rocq-parallel-spawn-task-firstcheck-v2.py','rocq-parallel-spawn-task-firstcheck-attempt2-stdoutstderr.log','rocq-parallel-spawn-task-attempt2-terminal-review-v1.json']:evidence.add(L/name)
p['preserved_evidence']={str(x):sha(x)for x in sorted(evidence)}
P=L/(S+'-firstcheck-proposal-v1.json');put(P,p)
text=OH.read_text().replace(OP.name,P.name).replace(sha(OP),sha(P)).replace(load(OP)['prior_checkpoint_sha256'],sha(C))
ast.parse(text);H=L/(S+'-firstcheck-v1.py');assert not H.exists();H.write_text(text)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_fidelity_sha256':sha(SR),'modules':mods,'closure':len(seen),'old_provider_modules':len(seen-set(mods)),'guards':p['guard_policy']},indent=2))
