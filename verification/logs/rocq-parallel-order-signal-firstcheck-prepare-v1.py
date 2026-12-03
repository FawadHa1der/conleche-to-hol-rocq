"""Prepare source bindings and guarded firstcheck metadata; never execute a compiler."""
from pathlib import Path
import ast,copy,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-order-signal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def put(path,obj):
 assert not path.exists();path.write_text(json.dumps(obj,indent=2)+'\n')
mods=['SourceParallelSpawnTaskOrder','SourceParallelSignalWaitValue'];C=L/'rocq-parallel-spawn-task-closure-checkpoint.json';c=load(C)
assert sha(C)=='b2d07312d4895a444c3da422f9f9cb487ea61389ea13700347283a819c6147fd' and len(c['objects'])==4426
sr=L/(S+'-root-source-review-v1.json');src=Path('/tmp')/sr.name;assert not sr.exists() and sha(src)=='e664da0bb3637a0e04ad27418dbe817e246c3622a35256590eb91d22c0b0e6ab';shutil.copyfile(src,sr)
oldorder=L/'rocq-parallel-spawn-task-order-source-proposal-v1.json';oldsig=L/'rocq-parallel-signal-wait-value-source-proposal-v2.json';o=load(oldorder);g=load(oldsig)
sources={};tables={}
for name in mods:
 path=R/'rocq'/(name+'.v');text=path.read_text();imports=sum((b.split()for b in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',text)),[])
 assert all(dep in c['objects']for dep in imports)
 sources[name]={'path':str(path),'sha256':sha(path),'source_text':text,'direct_imports':imports,'planned_theorems':re.findall(r'^(?:Lemma|Theorem)\s+(\w+)',text,re.M)}
 tables[name]={dep:{'source_path':str(R/'rocq'/(dep+'.v')),'object_path':str(N/'build'/(dep+'.vo')),**c['objects'][dep]}for dep in imports}
assert sources[mods[0]]['source_text']==o['source']['source_text'] and sources[mods[1]]['source_text']==g['source_text']
limits=['Only source-order and commitWait logical-value invariants; no new kernel acceptance at local compilation.','Full commit/driver transport beyond CommitReady and every nested foreign primitive selected by stored worker/main PCs remain open.','Signal arming is initial-zero plus a signal-only interval; repeated main writes are not included.','The physical-cell obstruction is a local owner-selected signal tick, not reachability of a complete native execution.','Native reference/task/shared-object identity, actor separation/native mapping, initialized runtime, marked installation, IO-error-producing workers, fairness and termination remain open.','The existing old ControlledWait relation is unchanged; no false physical-cell frame or blanket pointwise global erasure is claimed.']
binding={'status':'two_source_only_packets_bound_to_saved4426_no_compile','baseline_checkpoint':{'path':str(C),'sha256':sha(C)},'baseline_module_count':4426,'baseline_saved_commit_reported_by_root':'57dd247d6334af6f713710456a89b7e6aaa35289','new_source_order':mods,'sources':sources,'original_source_packets':{str(oldorder):sha(oldorder),str(oldsig):sha(oldsig)},'accepted_direct_provider_tables':tables,'historical_provider_correction':'Original Order packet preserves uncompiled State b3d2c1e6 and Reference observations. Current exact binding uses accepted4426 State1e34e33c/VOd262686c and Reference15e40161/VOb6b8bbc6; no historical bytes are rewritten. Signal original4424 providers are unchanged in4426.','original_limits':{'Order':o['explicit_limits'],'Signal':g['limitations']},'explicit_remaining_boundaries':limits,'root_source_review':str(sr),'root_source_review_sha256':sha(sr),'literal_upstream_excerpt':g['literal_source'],'proof_body_counts':[6,4],'no_source_edit_or_execution':True}
SP=L/(S+'-firstcheck-source-binding-v1.json');put(SP,binding)
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name)
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',(R/'rocq'/(name+'.v')).read_text()):
  for dep in block.split():visit(dep)
for name in mods:visit(name)
assert not(set(seen)-set(mods)-set(c['objects']))
p=copy.deepcopy(load(L/'rocq-parallel-spawn-task-firstcheck-proposal-v1.json'))
p.update(status='prepared_order_and_signal_local_firstchecks_only_no_launch',source_proposal=str(SP),source_proposal_sha256=sha(SP),independent_source_review=str(sr),independent_source_review_sha256=sha(sr),root_source_review=str(sr),root_source_review_sha256=sha(sr),prior_checkpoint=str(C.relative_to(R)),prior_checkpoint_sha256=sha(C),prior_modules=4426,new_modules=mods,sources=sources,direct_local_imports={name:row['direct_imports']for name,row in sources.items()},transitive_source_modules=len(seen),old_provider_modules=len(seen-set(mods)),missing_original_provider_modules=[],scope='Exactly two original-guard local compiles. Order derives ordered task origins and matching cells from the same joint history; SignalWaitValue derives logical read stability after actual initial arming and exhibits the physical-cell frame obstruction. No independent kernel acceptance or global source/native refinement is claimed.',explicit_remaining_boundaries=limits,prior_wrapper=str(L/'rocq-parallel-spawn-task-firstcheck-v1.py'),prior_wrapper_sha256=sha(L/'rocq-parallel-spawn-task-firstcheck-v1.py'),runtime_checks='Original strict builder verifies4426 prior source/object pairs and703 copied libraries before and after, and forbids rebuilding prior modules. Explicit retained State/Reference verifier is called as a statement and returns None; no assert on its return value.',current_shared_HEAD_observed_by_root='57dd247d6334af6f713710456a89b7e6aaa35289',head_not_used_as_compiler_baseline='exact_saved_4426_checkpoint_is_authoritative',retained_local_pairs={name:c['objects'][name]for name in ['SourceParallelSpawnTaskState','SourceParallelSpawnTaskReference']},retained_verifier_contract='Raises on mismatch, returns None on success; invoked as an expression statement before/after strict builder; never asserted.',metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for key,suffix in [('log','-firstcheck-attempt1.log'),('receipt','-firstcheck-attempt1-checkpoint.json'),('stdoutstderr','-firstcheck-attempt1-stdoutstderr.log')]:p[key]=str(L/(S+suffix));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
preserve=[SP,oldorder,oldsig,sr,L/'rocq-parallel-signal-wait-value-source-proposal-v1.json',L/'rocq-parallel-signal-wait-value-source-v1.v',L/'rocq-parallel-spawn-task-firstcheck-v1.py',L/'rocq-parallel-spawn-task-firstcheck-v2.py',L/'rocq-parallel-spawn-task-firstcheck-attempt2-stdoutstderr.log',L/'rocq-parallel-spawn-task-attempt2-terminal-review-v1.json',L/'rocq-parallel-spawn-task-firstcheck-attempt1-checkpoint.json']
p['preserved_evidence']={str(path):sha(path)for path in preserve}
P=L/(S+'-firstcheck-proposal-v1.json');put(P,p)
text=Path(p['prior_wrapper']).read_text().replace('rocq-parallel-spawn-task-firstcheck-proposal-v1.json',P.name).replace('156c935ff624333bc421f4365af926c2e8231b77331cc9bf18449674ba182b7a',sha(P)).replace('809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602',sha(C))
function="""def verify_retained():
 for name,row in p['retained_local_pairs'].items():
  assert sha(R/'rocq'/(name+'.v'))==row['source_sha256'],name
  for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==row[key],(name,ext)
verify_retained()
"""
needle="log=Path(p['log']);receipt=Path(p['receipt']);assert not log.exists()and not receipt.exists()\n";assert text.count(needle)==1;text=text.replace(needle,function+needle,1)
needle="d['passed_modules']=re.findall";assert text.count(needle)==1;text=text.replace(needle,"verify_retained()\nd['retained_local_pairs_verified']=p['retained_local_pairs']\n"+needle,1)
ast.parse(text);helper=L/(S+'-firstcheck-v1.py');assert not helper.exists();helper.write_text(text)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(helper),'source_binding_sha256':sha(SP),'sources':{n:r['sha256']for n,r in sources.items()},'transitive_sources':len(seen),'old_providers':len(seen-set(mods)),'direct_pairs':[len(tables[n])for n in mods]},indent=2))
