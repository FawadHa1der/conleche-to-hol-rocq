"""Source-only additive generator. Reads explicit source metadata, never runtime anchors."""
import ast,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v10'
M=E/'persistent-string-promotion-boundary-builder-source-v5'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def raw(p,h=None):
 b=p.read_bytes()
 if h is not None:assert sha(b)==h,str(p)
 return b
def doc(p,h=None):return json.loads(raw(p,h))
def save(p,s):
 assert not p.exists(),str(p)
 p.write_bytes(s.encode()if isinstance(s,str)else (json.dumps(s,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
def replace_function(source,name,new):
 n=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name==name)
 lines=source.splitlines(keepends=True);return ''.join(lines[:n.lineno-1])+new.rstrip()+'\n'+''.join(lines[n.end_lineno:])
def function(source,name):
 n=next(n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name==name)
 return ast.get_source_segment(source,n)
def assignment(source,name,value):
 matches=[n for n in ast.parse(source).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 assert len(matches)==1,(name,len(matches));n=matches[0];lines=source.splitlines(keepends=True)
 return ''.join(lines[:n.lineno-1])+name+' = '+value+'\n'+''.join(lines[n.end_lineno:])

oldplan=doc(C/'persistent-string-promotion-launcher-candidate-v9.json','831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a')
recipe_path=C/'persistent-string-promotion-launch-candidate-v5.json'
recipe=doc(recipe_path,'339c584bc8f92fbcebcdb35f7928c67702e8601dcd33625d983b0655d4466dde')
source=raw(H/'source_migration.py').decode()
plan=json.loads(json.dumps(oldplan));plan['schema']='persistent_string_promotion_recovery_source_plan_v10'
plan['source_root_review_path']=str(C/'persistent-string-promotion-recovery-root-source-review-v10.json')
plan['source_root_review_schema']='persistent_string_promotion_recovery_root_source_review_v10'
plan['current_recipe']={'path':str(recipe_path),'sha256':sha(raw(recipe_path))};plan['recipe']=plan['current_recipe']
for k in ('command_argv','resource_contract','concrete_recipe'):plan[k]=recipe[k]
plan['destinations']={k:recipe['destinations'][k]for k in ('build','log','outer_evidence')}
plan['expected_request_sha256']=recipe['expected_request']['sha256']
plan['historical_source_migration']={'source':{'path':str(H/'source_migration.py'),'sha256':sha(source.encode())},
 'canonical_path':str(R/'rocq/AguaLArenaPoolCopy0Loop.v'),'old_sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f',
 'current_sha256':'9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6',
 'retained_before':{'path':str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),'sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'},
 'failed_session':35992,'whole_preservation_required':True,'historical_canonical_identity_reasserted':False}
plan['accepted_design']['current_recipe_successor']='Only V5 current recipe/three request paths and one proof-source hash change; old V4 review is historical through exact one-entry retained source view.'
plan['source_inputs'][str(H/'source_migration.py')]=sha(source.encode())
incident_path=C/'persistent-string-promotion-generation4-independent-fixture-incident-root-v1.json'
incident=doc(incident_path,'04b3692973e7068bc8aabac855d77ea500c0c4288fa5ee7d5e031e3c07af6f73')
plan['source_inputs'][str(incident_path)]=sha(raw(incident_path))
for value in incident['checked_source_and_failure_records']:plan['source_inputs'][value['path']]=value['sha256']
for value in [plan['current_recipe'],plan['historical_source_migration']['retained_before'],*[recipe[k]for k in ('producer','plan','pins','expected_request','concrete_recipe','source_delta','reuse_derivation')]]:
 plan['source_inputs'][value['path']]=value['sha256']
deps=doc(pathlib.Path(recipe['plan']['path']),recipe['plan']['sha256'])
for row in deps['modules'].values():plan['source_inputs'][str(R/row['path'])]=row['sha256']
plan_path=C/'persistent-string-promotion-launcher-candidate-v10.json';save(plan_path,plan);plan_sha=sha(raw(plan_path))

outer=raw(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f').decode()
outer=assignment(outer,'V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v10.json'")
outer=assignment(outer,'V7_PLAN_SHA',repr(plan_sha))
insert=source+'\nV10_BUILD=Path('+repr(recipe['destinations']['build'])+')\nV10_LOG=Path('+repr(recipe['destinations']['log'])+')\nV10_OUT=Path('+repr(recipe['destinations']['outer_evidence'])+')\n'
insert+='\n'+function(outer,'save').replace('def save(', 'def v10_save(').replace('(OUT/name)','(V10_OUT/name)')+'\n\n'
mark='def v7_checked_frame(';assert outer.count(mark)==1;outer=outer.replace(mark,insert+mark)
pre=function(outer,'preflight_v7').replace("persistent_string_promotion_recovery_source_plan_v9","persistent_string_promotion_recovery_source_plan_v10")
pre=pre.replace("snapshot.file(__file__);recipe=verify_recipe(snapshot,plan)","snapshot.file(__file__)\n    canonical=canonical_gate_path(snapshot,gate_path);gate=snapshot.json(canonical,gate_sha)\n    history=v10_doc(snapshot,gate['post_disposition_history']);provenance=v10_provenance(snapshot,history)\n    plan,recipe=v10_verify_current_recipe(snapshot,v7plan,plan,provenance)")
for name in ('BUILD','LOG','OUT'):pre=pre.replace(name,'V10_'+name)
# Replacement above touches identifiers only in the preflight's path references.
outer=replace_function(outer,'preflight_v7',pre)
main=function(outer,'main_v7')
import re
for name in ('BUILD','LOG','OUT'):main=re.sub(r'\b'+name+r'\b','V10_'+name,main)
main=re.sub(r'\bsave\(','v10_save(',main);outer=replace_function(outer,'main_v7',main)
outer_path=E/'launch-persistent-string-promotion-actual-v10.py';save(outer_path,outer);outer_sha=sha(raw(outer_path))

guard=raw(E/'run-persistent-string-promotion-guard-v9.py','bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e').decode()
for name,value in [('V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v10.json'"),('V7_PLAN_SHA',repr(plan_sha)),
 ('V7_OUTER',"CLOUD/'evidence/launch-persistent-string-promotion-actual-v10.py'"),('V7_OUTER_SHA',repr(outer_sha)),
 ('V7_REVIEW',"CLOUD/'persistent-string-promotion-recovery-root-source-review-v10.json'")]:guard=assignment(guard,name,value)
guard=guard.replace('def v7_source_authority(',source+'\ndef v7_source_authority(')
authority=function(guard,'v7_source_authority').replace('persistent_string_promotion_recovery_root_source_review_v9','persistent_string_promotion_recovery_root_source_review_v10')
guard=replace_function(guard,'v7_source_authority',authority)
main=function(guard,'main_v7').replace('persistent_string_promotion_recovery_source_plan_v9','persistent_string_promotion_recovery_source_plan_v10')
main=main.replace("probe.map(plan['source_inputs']);v7_bind_base_source_closure(probe);probe.finish()", "probe.map(plan['source_inputs'])\n    provenance=v10_provenance(probe,v10_doc(probe,gate['post_disposition_history']))\n    v7_bind_base_source_closure(V10HistoricalSourceView(probe,'bound',provenance));probe.finish()")
guard=replace_function(guard,'main_v7',main)
guard_path=E/'run-persistent-string-promotion-guard-v10.py';save(guard_path,guard);guard_sha=sha(raw(guard_path))

# The materializer draft is deliberately unready until independent/root V10
# source clearance hashes are supplied to a later additive finalization.
materializer=raw(E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py','b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5').decode()
ns={};node=next(n for n in ast.parse(materializer).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets))
exec(compile(ast.Module(body=[n for n in ast.parse(materializer).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('ROOT','CLOUD','E','SOURCES')],type_ignores=[]),'<source descriptor literals>','exec'),ns)
sources=ns['SOURCES'];sources.update(plan=(str(plan_path),plan_sha),guard=(str(guard_path),guard_sha),outer=(str(outer_path),outer_sha),
 source_root=(str(C/'persistent-string-promotion-recovery-root-source-review-v10.json'),None),
 source_peer=(str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json'),None),
 source_migration=(str(H/'source_migration.py'),sha(source.encode())))
materializer=assignment(materializer,'SOURCES',repr(sources))
materializer=assignment(materializer,'OUTPUT',"E+'/persistent-string-promotion-boundary-bindings-v5'")
select=function(materializer,'retained_pure_functions')
old=" return legacy,guard"
extra=""" # Select the exact embedded source migration in both physical interfaces.
 migration_tree=ast.parse(memory.raw(ref('source_migration')))
 migration_nodes=[n for n in migration_tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
 migration_names={n.name for n in migration_nodes if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 migration_constants={n.targets[0].id for n in migration_nodes if isinstance(n,ast.Assign)}
 for key,target in [('outer',legacy),('guard',guard)]:
  selected=[n for n in ast.parse(memory.raw(ref(key))).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in migration_names or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in migration_constants]
  require([ast.dump(n,include_attributes=False)for n in selected]==[ast.dump(n,include_attributes=False)for n in migration_nodes],'exact V10 embedded migration source differs')
  exec(compile(ast.Module(body=selected,type_ignores=[]),'<pinned V10 historical/current source migration>','exec'),target)
 return legacy,guard"""
assert select.count(old)==1;select=select.replace(old,extra);materializer=replace_function(materializer,'retained_pure_functions',select)
sc=function(materializer,'source_closure').replace('def source_closure(memory,plan,guard):','def source_closure(memory,plan,guard,provenance):')
sc=sc.replace('persistent_string_promotion_recovery_root_source_review_v9','persistent_string_promotion_recovery_root_source_review_v10')
sc=sc.replace("guard['v7_bind_base_source_closure'](memory)","guard['v7_bind_base_source_closure'](guard['V10HistoricalSourceView'](memory,'bound',provenance))")
materializer=replace_function(materializer,'source_closure',sc)
prep=function(materializer,'prepare').replace('persistent_string_promotion_recovery_source_plan_v9','persistent_string_promotion_recovery_source_plan_v10')
prep=prep.replace("legacy,guard=retained_pure_functions(memory,checked['post']);root=source_closure(memory,plan,guard)","legacy,guard=retained_pure_functions(memory,checked['post'])\n provenance=legacy['v10_provenance'](memory,{'jobs':binding['post_disposition_jobs']})\n root=source_closure(memory,plan,guard,provenance)")
prep=prep.replace("legacy['verify_recipe'](snapshot,base);previous=legacy['predecessors'](snapshot,base)","base,_=legacy['v10_verify_current_recipe'](snapshot,plan,base,provenance)\n previous=legacy['predecessors'](snapshot,base)")
materializer=replace_function(materializer,'prepare',prep)
save(M/'materialize_boundary.draft.py',materializer)

def defs(s):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
conservation={}
for name,before,after in [('outer',raw(E/'launch-persistent-string-promotion-actual-v9.py').decode(),outer),('guard',raw(E/'run-persistent-string-promotion-guard-v9.py').decode(),guard),('materializer',raw(E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py').decode(),materializer)]:
 a,b=defs(before),defs(after);conservation[name]={'unchanged':[k for k in a if a[k]==b.get(k)],'changed':[k for k in a if k in b and a[k]!=b[k]],'added':[k for k in b if k not in a],'removed':[k for k in a if k not in b]}
 assert not conservation[name]['removed']
save(H/'conservation.json',conservation)
save(H/'source-generation.json',{'schema':'persistent_string_promotion_v10_source_generation_v1','plan':{'path':str(plan_path),'sha256':plan_sha},'outer':{'path':str(outer_path),'sha256':outer_sha},'guard':{'path':str(guard_path),'sha256':guard_sha},'materializer_draft':{'path':str(M/'materialize_boundary.draft.py'),'sha256':sha(materializer.encode())},'source_migration_sha256':sha(source.encode()),'actual_anchors_resolved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_generated':True,'plan_sha256':plan_sha,'outer_sha256':outer_sha,'guard_sha256':guard_sha,'materializer_draft_sha256':sha(materializer.encode()),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
