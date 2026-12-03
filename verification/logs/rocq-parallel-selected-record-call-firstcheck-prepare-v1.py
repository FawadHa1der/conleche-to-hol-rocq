"""Freeze typed reply/call sources for reviewed local firstchecks only; no compiler."""
from pathlib import Path
import ast,copy,hashlib,json,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-selected-record-call'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def put(p,v):
 assert not p.exists(),p
 p.write_text(json.dumps(v,indent=2)+'\n')
Q=L/(S+'-source-proposal-v2.json');assert sha(Q)=='4d7039610fb84b4762435011807e808afdea071fdb7d3108b6ead72d0211686b';q=load(Q)
C=L/'rocq-parallel-concrete-record-closure-checkpoint.json';c=load(C);assert sha(C)=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d'and len(c['objects'])==4430
mods=q['new_source_order'];sources={};providers={};earlier=set()
for name in mods:
 row=q['sources'][name];path=Path(row['path']);text=path.read_text();assert sha(path)==row['sha256']and text==row['source_text'];imports=sum((x.split()for x in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',text)),[])
 assert set(imports)<=set(c['objects'])|earlier and name not in c['objects'];assert not(N/'build'/(name+'.vo')).exists()
 sources[name]={'path':str(path),'sha256':sha(path),'source_text':text,'direct_imports':imports,'planned_theorems':re.findall(r'^(?:Lemma|Theorem)\s+(\w+)',text,re.M)}
 providers[name]={x:{'source_path':str(R/'rocq'/(x+'.v')),'object_path':str(N/'build'/(x+'.vo')),**c['objects'][x]}for x in imports if x in c['objects']};earlier.add(name)
limits=q['remaining_obligations'];SP=L/(S+'-firstcheck-source-binding-v1.json')
binding={'status':'uncompiled_reply_shape_and_selected_call_bound_to_saved4430','baseline_checkpoint':{'path':str(C),'sha256':sha(C)},'baseline_module_count':4430,'new_source_order':mods,'sources':sources,'accepted_direct_provider_tables':providers,'new_source_dependencies':q['fresh_dependency_order'],'literal_upstream_excerpts':q['literal_upstream_excerpts'],'explicit_remaining_boundaries':limits,'source_fidelity':q['semantic_connection'],'source_review_kind':'Author source-fidelity audit; independent root review required. No compilation or proof execution.','proof_body_counts':[len(sources[n]['planned_theorems'])for n in mods],'no_compiler_proof_FIFO_parent_Docker_Git_action':True,'source_packet':str(Q),'source_packet_sha256':sha(Q),'original_packet':q['prior_packet'],'parameter_correction':q['correction']};put(SP,binding)
SR=L/(S+'-source-fidelity-review-v1.json');review={'status':'author_source_fidelity_review_no_compiler','source_proposal':str(SP),'source_proposal_sha256':sha(SP),'original_source_statements_frozen':True,'sources':{n:x['sha256']for n,x in sources.items()},'provider_counts':{n:len(x)for n,x in providers.items()},'limitations':limits,'root_independent_prebuild_review_required':True,'source_tactic_precaution':'No Module aliases; Selected.Step applications use retained ds/hash/base/gate/jobs only. Selected.actual/foreign and old RecordCall.Step retain the full mode/fuel/pins/parts theorem parameters.','no_claim_that_source_proofs_have_executed':True,'semantic_premise_audit':{'reply_shape':'Derived from actual invocation/ticks/foreign frames; no expected reply premise.','waiting_interval':'Finite selected-PC trace with operational Waiting guards, not target RecordCall history. Existence/termination of such an interval is not proved.','worker_claim':'Existing Claim is a conclusion with bool decoded from actual reply; its runtime is an exact scheduled lift, not arbitrary whole-driver endpoint.','missing_claim':'Original missing-array branch remains false and needs no invented physical operation.'}};put(SR,review)
seen=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',(R/'rocq'/(m+'.v')).read_text()):
  for dep in block.split():visit(dep)
for m in mods:visit(m)
assert not(seen-set(mods)-set(c['objects']))
OP=L/'rocq-parallel-concrete-record-firstcheck-proposal-v1.json';OH=L/'rocq-parallel-concrete-record-firstcheck-v1.py';p=copy.deepcopy(load(OP))
p.update(status='prepared_two_typed_reply_local_firstchecks_only_no_launch',source_proposal=str(SP),source_proposal_sha256=sha(SP),source_fidelity_review=str(SR),source_fidelity_review_sha256=sha(SR),prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_modules=4430,new_modules=mods,sources=sources,direct_local_imports={m:x['direct_imports']for m,x in sources.items()},transitive_source_modules=len(seen),old_provider_modules=len(seen-set(mods)),missing_original_provider_modules=[],scope='Two firstchecks only: actual reference reply shape and the selected record-PC interval derive typed RecordCall.Runs and worker Claim. Outer nextReady/worker/Main entry and full driver integration remain open.',explicit_remaining_boundaries=limits,prior_wrapper=str(OH),prior_wrapper_sha256=sha(OH),predecessor_proposal=str(OP),predecessor_proposal_sha256=sha(OP),runtime_checks='Strict builder verifies4430 exact prior pairs and703 libraries before/after and forbids prior rebuilds; void retained verifier remains called, never asserted.',current_shared_HEAD_observed_by_root='adbb0635fd5d3b95f6eb56535b5c08d0dadb401b',head_not_used_as_compiler_baseline='exact_saved_4430_checkpoint_is_authoritative',retained_local_pairs={m:c['objects'][m]for m in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference','SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue','SourcePromiseConcreteRecordStep','SourcePromiseSelectedRecordInstructions']},metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for k,suffix in [('log','-firstcheck-attempt1.log'),('receipt','-firstcheck-attempt1-checkpoint.json'),('stdoutstderr','-firstcheck-attempt1-stdoutstderr.log')]:p[k]=str(L/(S+suffix));assert not Path(p[k]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
evidence={Q,Path(q['prior_packet']['path']),SP,SR,OP,OH,Path(__file__).resolve(),Path(q['correction']['diff'])}
for version in ['v1','v2']:
 packet=load(L/(S+'-source-proposal-'+version+'.json'))
 evidence.update(Path(row['immutable_archive'])for row in packet['sources'].values())
evidence.update(L/x for x in ['rocq-parallel-spawn-task-firstcheck-v2.py','rocq-parallel-spawn-task-firstcheck-attempt2-stdoutstderr.log','rocq-parallel-spawn-task-attempt2-terminal-review-v1.json'])
p['preserved_evidence']={str(z):sha(z)for z in sorted(evidence)}
P=L/(S+'-firstcheck-proposal-v1.json');put(P,p)
h=OH.read_text().replace(OP.name,P.name).replace(sha(OP),sha(P)).replace('feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4',sha(C));ast.parse(h);H=L/(S+'-firstcheck-v1.py');assert not H.exists();H.write_text(h)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_binding_sha256':sha(SP),'source_fidelity_sha256':sha(SR),'sources':{m:x['sha256']for m,x in sources.items()},'provider_counts':{m:len(x)for m,x in providers.items()},'closure':len(seen),'old_provider_modules':len(seen-set(mods))},indent=2))
