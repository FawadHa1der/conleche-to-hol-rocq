"""Generate inert V11 plan/guard/outer from frozen components; no runtime reads."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';I=H/'integration01';D=H/'draft02'
checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt'),'source/metadata read scope'
 b=p.read_bytes();s=digest(b);assert h is None or h==s,(str(p),s,h);checked[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def function(s,name):
 n=next(n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)and n.name==name);return ast.get_source_segment(s,n)
def replace_function(s,name,new):
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)and n.name==name];assert len(nodes)==1;n=nodes[0];lines=s.splitlines(keepends=True)
 return ''.join(lines[:n.lineno-1])+new.rstrip()+'\n'+''.join(lines[n.end_lineno:])
def assign(s,name,value):
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name];assert len(nodes)==1,(name,len(nodes));n=nodes[0];lines=s.splitlines(keepends=True)
 return ''.join(lines[:n.lineno-1])+name+' = '+value+'\n'+''.join(lines[n.end_lineno:])
def selected_constants(s,names,namespace=None):
 ns={}if namespace is None else dict(namespace)
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in names]
 assert {n.targets[0].id for n in nodes}==set(names)
 allowed=(ast.Expression,ast.Constant,ast.Dict,ast.Set,ast.List,ast.Tuple,ast.Name,ast.Load,ast.BinOp,ast.Add)
 assert all(all(isinstance(x,allowed)for x in ast.walk(n.value))for n in nodes),'literal-only descriptor expressions'
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<fixed descriptor literals>','exec'),ns);return ns
def definitions(s):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(s):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}

component=doc(D/'component-freeze.json','6d4a9ac4444966bbdb7c9a7178b28b7765553fa74c258f50b64519ce0dfbfc13')
doc(D/'component-manifest.json','0638f38c21791c9c5bd703bb66464b28b59e8dca4808ea6d669e426f95474b5d')
migration=raw(D/'source_migration_v11.draft.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
helper=raw(D/'recovery_operational_v11.draft.py','df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1')
old_migration=raw(E/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py','54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5').decode()
assert migration.startswith(old_migration)
for key,text in [('migration',migration.encode()),('helper',helper)]:assert component[key]['sha256']==digest(text)
old_plan_path=C/'persistent-string-promotion-launcher-candidate-v10.json'
old_plan=doc(old_plan_path,'a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb')
recipe_ref={'path':str(C/'persistent-string-promotion-launch-candidate-v6.json'),'sha256':'6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'}
recipe=doc(recipe_ref['path'],recipe_ref['sha256']);deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
assert len(pins)==len(deps['modules'])==len(deps['order'])==694 and sum(len(v['imports'])for v in deps['modules'].values())==6675
assert pins['AguaLArenaPoolCopy0']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d' and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
static=selected_constants(migration,{'V11_STATIC_PROVENANCE','V11_POOL_REPAIR_REVIEW','V11_FAILED_COLLECTION','V11_FROZEN_V10','V11_GENERATION5_ROUTE'})
route_names={'V11_G5_SOURCE','V11_G5_OUTER','V11_G5_EVIDENCE_ROOT','V11_G5_ATTEMPT','V11_G5_ANCHORS','V11_FAILURE_METADATA','V11_FAILED_JOB_ANCHORS','V11_FAILED_CONTROL_HISTORY'}
route=selected_constants(helper.decode(),route_names,{'ROOT':str(R),'CLOUD':str(C),'E':str(E)})
for value in [*static['V11_STATIC_PROVENANCE'].values(),static['V11_POOL_REPAIR_REVIEW'],static['V11_FAILED_COLLECTION'],
              *static['V11_GENERATION5_ROUTE'].values(),route['V11_FAILURE_METADATA'],route['V11_FAILED_CONTROL_HISTORY'],*route['V11_FAILED_JOB_ANCHORS'].values()]:
 raw(value['path'],value['sha256'])
migration_path=H/'source_migration.py';helper_path=H/'recovery_operational_v11.py'
plan=copy.deepcopy(old_plan);plan['schema']='persistent_string_promotion_recovery_source_plan_v11'
plan['source_root_review_path']=str(C/'persistent-string-promotion-recovery-root-source-review-v11.json')
plan['source_root_review_schema']='persistent_string_promotion_recovery_root_source_review_v11'
plan['current_recipe']=recipe_ref;plan['recipe']=recipe_ref
for key in ('command_argv','resource_contract','concrete_recipe'):plan[key]=recipe[key]
plan['destinations']={key:recipe['destinations'][key]for key in ('build','log','outer_evidence')}
plan['expected_request_sha256']=recipe['expected_request']['sha256']
plan['modules']['recovery']={'path':str(helper_path),'sha256':digest(helper)}
plan['static_provenance']=static['V11_STATIC_PROVENANCE']
plan['historical_pool_source_migration']={
 'source':{'path':str(migration_path),'sha256':digest(migration.encode())},
 'canonical_path':str(R/'rocq/AguaLArenaPoolCopy0.v'),'old_sha256':'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280',
 'current_sha256':pins['AguaLArenaPoolCopy0'],'retained_before':{'path':str(E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'),'sha256':'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'},
 'failed_session':73700,'whole_preservation_required':True,'historical_canonical_identity_reasserted':False,
 'loop_migration_retained':copy.deepcopy(old_plan['historical_source_migration'])}
plan['accepted_design']['current_recipe_successor']='Exact V6 recipe and Pool proof-source5167; frozen V10/V5 verifier through Pool-only history view, original Loop view retained, V6 sources checked physically.'
plan['accepted_design']['generation5_history']='Exact failed73700 raw-15 receipt and complete controls; exact successful64642 archive route with preserved untimed poll wrappers and complete2550-input union. No generic negative-exit or schema fallback.'
plan['accepted_design']['static_and_runtime_authority']='Eight completed archive/promotion descriptors are static provenance only. All18 source-plan actual anchors remain null; fresh history/absence/independent boundary/one-shot gate remain runtime inputs.'
def put(value):
 p,h=value['path'],value['sha256'];assert type(p)is str and type(h)is str and len(h)==64
 plan['source_inputs'][p]=h
for value in [recipe_ref,static['V11_FROZEN_V10'],*static['V11_STATIC_PROVENANCE'].values(),*static['V11_GENERATION5_ROUTE'].values(),static['V11_POOL_REPAIR_REVIEW'],static['V11_FAILED_COLLECTION'],
              plan['historical_pool_source_migration']['retained_before'],plan['historical_pool_source_migration']['source'],plan['modules']['recovery'],
              *[recipe[key]for key in ('producer','plan','pins','expected_request','concrete_recipe','source_delta','reuse_derivation','pending_source_substitution')],
              route['V11_FAILURE_METADATA'],route['V11_FAILED_CONTROL_HISTORY'],*route['V11_FAILED_JOB_ANCHORS'].values()]:put(value)
for name,value in route['V11_G5_ANCHORS'].items():
 if name not in ('archive','receipt'):put(value)
for p in (D/'component-freeze.json',D/'component-manifest.json'):put({'path':str(p),'sha256':checked[str(p)]})
for name,row in deps['modules'].items():
 assert row['sha256']==pins[name];put({'path':str(R/row['path']),'sha256':row['sha256']})
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
assert plan['source_inputs'][str(R/'rocq/AguaLArenaPoolCopy0.v')]==pins['AguaLArenaPoolCopy0']
plan_path=C/'persistent-string-promotion-launcher-candidate-v11.json';plan_bytes=encode(plan);plan_sha=digest(plan_bytes)

old_outer=raw(E/'launch-persistent-string-promotion-actual-v10.py','790d5c14700c0746ba3578c870171632a3f58c6612402ce49c21e694aafda2e7').decode()
assert old_outer.count(old_migration)==1;outer=old_outer.replace(old_migration,migration,1)
outer=assign(outer,'V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v11.json'")
outer=assign(outer,'V7_PLAN_SHA',repr(plan_sha))
addition="\nV11_BUILD=Path("+repr(recipe['destinations']['build'])+")\nV11_LOG=Path("+repr(recipe['destinations']['log'])+")\nV11_OUT=Path("+repr(recipe['destinations']['outer_evidence'])+")\n\n"
addition+=function(old_outer,'v10_save').replace('def v10_save(', 'def v11_save(').replace('(V10_OUT/name)','(V11_OUT/name)')+'\n\n'
mark='def v7_checked_frame(';assert outer.count(mark)==1;outer=outer.replace(mark,addition+mark,1)
pre=function(outer,'preflight_v7');assert pre.count('persistent_string_promotion_recovery_source_plan_v10')==1
pre=pre.replace('persistent_string_promotion_recovery_source_plan_v10','persistent_string_promotion_recovery_source_plan_v11')
old="history=v10_doc(snapshot,gate['post_disposition_history']);provenance=v10_provenance(snapshot,history)\n    plan,recipe=v10_verify_current_recipe(snapshot,v7plan,plan,provenance)"
new="history=v10_doc(snapshot,gate['post_disposition_history'])\n    loop_provenance=v10_provenance(snapshot,history);pool_provenance=v11_pool_provenance(snapshot,history)\n    plan,recipe=v11_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance)"
assert pre.count(old)==1;pre=pre.replace(old,new)
for name in ('BUILD','LOG','OUT'):pre=re.sub(r'\bV10_'+name+r'\b','V11_'+name,pre)
outer=replace_function(outer,'preflight_v7',pre)
main=function(outer,'main_v7')
for name in ('BUILD','LOG','OUT'):main=re.sub(r'\bV10_'+name+r'\b','V11_'+name,main)
main=re.sub(r'\bv10_save\(','v11_save(',main);outer=replace_function(outer,'main_v7',main)
outer_path=E/'launch-persistent-string-promotion-actual-v11.py';outer_sha=digest(outer.encode())

old_guard=raw(E/'run-persistent-string-promotion-guard-v10.py','a90388f86cb6221976e3562a3162756edccfa8e508809e96f88ce7cfb933154a').decode()
assert old_guard.count(old_migration)==1;guard=old_guard.replace(old_migration,migration,1)
for name,value in [('V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v11.json'"),('V7_PLAN_SHA',repr(plan_sha)),
                   ('V7_OUTER',"CLOUD/'evidence/launch-persistent-string-promotion-actual-v11.py'"),('V7_OUTER_SHA',repr(outer_sha)),
                   ('V7_REVIEW',"CLOUD/'persistent-string-promotion-recovery-root-source-review-v11.json'"),('V7_MODULES',repr(plan['modules']))]:guard=assign(guard,name,value)
authority=function(guard,'v7_source_authority');assert authority.count('persistent_string_promotion_recovery_root_source_review_v10')==1
authority=authority.replace('persistent_string_promotion_recovery_root_source_review_v10','persistent_string_promotion_recovery_root_source_review_v11');guard=replace_function(guard,'v7_source_authority',authority)
main=function(guard,'main_v7');assert main.count('persistent_string_promotion_recovery_source_plan_v10')==1
main=main.replace('persistent_string_promotion_recovery_source_plan_v10','persistent_string_promotion_recovery_source_plan_v11')
old="provenance=v10_provenance(probe,v10_doc(probe,gate['post_disposition_history']))\n    v7_bind_base_source_closure(V10HistoricalSourceView(probe,'bound',provenance));probe.finish()"
new="history=v10_doc(probe,gate['post_disposition_history'])\n    loop_provenance=v10_provenance(probe,history);pool_provenance=v11_pool_provenance(probe,history)\n    historical_pool=V11PoolHistoricalSourceView(probe,'bound',pool_provenance)\n    v7_bind_base_source_closure(V10HistoricalSourceView(historical_pool,'bound',loop_provenance));probe.finish()"
assert main.count(old)==1;main=main.replace(old,new);guard=replace_function(guard,'main_v7',main)
guard_path=E/'run-persistent-string-promotion-guard-v11.py';guard_sha=digest(guard.encode())

conservation={}
for name,before,after,allowed_functions,allowed_assignments in [
 ('guard',old_guard,guard,{'v7_source_authority','main_v7'},{'V7_PLAN','V7_PLAN_SHA','V7_OUTER','V7_OUTER_SHA','V7_REVIEW','V7_MODULES'}),
 ('outer',old_outer,outer,{'preflight_v7','main_v7'},{'V7_PLAN','V7_PLAN_SHA'})]:
 a,b=definitions(before),definitions(after);aa,bb=assignments(before),assignments(after)
 changed={k for k in a if a[k]!=b.get(k)};changed_assignments={k for k in aa if aa[k]!=bb.get(k)}
 assert set(a)<=set(b) and changed==allowed_functions and set(aa)<=set(bb) and changed_assignments==allowed_assignments,(name,changed,changed_assignments)
 assert after.count(migration)==1 and all(b[k]==v for k,v in definitions(old_migration).items())
 ast.parse(after)
 conservation[name]={'unchanged_functions':[k for k in a if a[k]==b[k]],'changed_functions':sorted(changed),'added_functions':[k for k in b if k not in a],
                     'changed_assignments':sorted(changed_assignments),'added_assignments':[k for k in bb if k not in aa],
                     'removed_functions':[],'removed_assignments':[],'complete_migration_fragment_byte_identical':True,'all_old_V10_migration_definitions_unchanged':True}
conservation.update(source_plan_actual_anchors_18_remain_null=True,current_source_metadata_modules=694,current_source_metadata_import_edges=6675,
                    changed_current_source_from_V5='AguaLArenaPoolCopy0 only; Loop9b unchanged',canonical_native_or_archive_payload_rehashed=False,
                    runtime_prepare_scan_compiler_audit_executed=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
outputs={migration_path:migration.encode(),helper_path:helper,plan_path:plan_bytes,outer_path:outer.encode(),guard_path:guard.encode()}
for p in outputs:assert not p.exists(),str(p)
for p,b in outputs.items():
 with p.open('xb')as f:f.write(b)
result={'schema':'persistent_string_promotion_v11_inert_combined_source_generation_v1',
 'plan':{'path':str(plan_path),'sha256':plan_sha},'outer':{'path':str(outer_path),'sha256':outer_sha},'guard':{'path':str(guard_path),'sha256':guard_sha},
 'helper':plan['modules']['recovery'],'migration':{'path':str(migration_path),'sha256':digest(migration.encode())},
 'source_input_declarations':len(plan['source_inputs']),'actual_anchors_resolved':False,'current_canonical_source_bytes_rechecked':False,
 'native_or_archive_payload_rehashed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw(Path(__file__))
for p,value in [(I/'conservation.json',conservation),(I/'source-generation.json',result),(I/'generator-source-metadata-reads.json',{'checked_files':checked,'scope':'Finite source and metadata bytes only; plan source pins are declarations, not current payload checks.','proof_acceptance':False,'full_port_complete':False})]:
 with p.open('xb')as f:f.write(encode(value))
print(json.dumps(result,sort_keys=True))
