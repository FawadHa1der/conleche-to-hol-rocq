"""Generate inert V12 plan/guard/outer from frozen source components only."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12';I=Path(__file__).parent;checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt')
 b=p.read_bytes();s=digest(b);assert h is None or h==s,(str(p),h,s);checked[str(p)]=s;return b
def doc(p,h=None):return json.loads(raw(p,h))
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ref(p,h=None):return {'path':str(p),'sha256':digest(raw(p,h))}
def part(s,n):
 nodes=[x for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))and x.name==n];assert len(nodes)==1,n
 return ast.get_source_segment(s,nodes[0])
def change(s,a,b,n=1):assert s.count(a)==n,(a,s.count(a),n);return s.replace(a,b)
def function(s,n,value):return change(s,part(s,n),value)
def assignment(s,n,value):
 nodes=[x for x in ast.parse(s).body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id==n];assert len(nodes)==1,n
 return change(s,ast.get_source_segment(s,nodes[0]),n+' = '+value)
def defs(s):return {x.name:ast.get_source_segment(s,x)for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
def assigns(s):return {x.targets[0].id:ast.dump(x,include_attributes=False)for x in ast.parse(s).body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)}
def constants(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id.startswith('V12_')]
 ns={'ROOT':str(R),'CLOUD':str(C),'E':str(E)};allowed=(ast.Constant,ast.Dict,ast.Set,ast.List,ast.Tuple,ast.Name,ast.Load,ast.BinOp,ast.Add,ast.UnaryOp,ast.USub)
 assert all(all(isinstance(x,allowed)for x in ast.walk(n.value))for n in nodes),'only closed literal source constants'
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<frozen V12 literals>','exec'),ns);return {n.targets[0].id:ns[n.targets[0].id]for n in nodes}
assert len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])
migration=raw(H/'migration/source_migration_v12.draft02.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode()
helper=raw(H/'routes/revision2/recovery_operational_v12.draft.py',sys.argv[1]).decode()
mf=doc(H/'migration/component-freeze.json','0b89326c6195b638b428c3eabb2619cf2b11eb2d81730df05c85b3cd1ecb52eb');assert mf['migration']['sha256']==digest(migration.encode())
route_freeze=ref(H/'routes/revision2/source-freeze.json');route_manifest=ref(H/'routes/revision2/source-manifest.json')
oldmigration=raw(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
assert migration.startswith(oldmigration) and all(defs(migration)[k]==v for k,v in defs(oldmigration).items())
assert digest(part(helper,'Inputs').encode())=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23'
oldplan_ref=ref(C/'persistent-string-promotion-launcher-candidate-v11.json','5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e');oldplan=doc(oldplan_ref['path'],oldplan_ref['sha256'])
recipe_ref=ref(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2');recipe=doc(recipe_ref['path'],recipe_ref['sha256'])
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256']);mc=constants(migration);hc=constants(helper)
assert len(pins)==len(deps['modules'])==len(deps['order'])==694 and sum(len(x['imports'])for x in deps['modules'].values())==6675
assert pins['AguaLArenaPoolCopy0']==mc['V12_POOL_NEW'] and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
mpath=H/'source_migration.py';hpath=H/'recovery_operational_v12.py'
plan=copy.deepcopy(oldplan);plan.update(schema='persistent_string_promotion_recovery_source_plan_v12',source_root_review_path=str(C/'persistent-string-promotion-recovery-root-source-review-v12.json'),source_root_review_schema='persistent_string_promotion_recovery_root_source_review_v12',current_recipe=recipe_ref,recipe=recipe_ref)
for key in ('command_argv','resource_contract','concrete_recipe'):plan[key]=recipe[key]
plan['destinations']={k:recipe['destinations'][k]for k in ('build','log','outer_evidence')};plan['expected_request_sha256']=recipe['expected_request']['sha256'];plan['modules']['recovery']={'path':str(hpath),'sha256':digest(helper.encode())}
plan['previous_static_provenance']=copy.deepcopy(plan['static_provenance']);plan['static_provenance']=mc['V12_STATIC_PROVENANCE']
plan['historical_v6_pool_source_migration']={'source':{'path':str(mpath),'sha256':digest(migration.encode())},'canonical_path':mc['V12_POOL_SOURCE'],'old_sha256':mc['V12_POOL_OLD'],'current_sha256':mc['V12_POOL_NEW'],'retained_before':{'path':mc['V12_POOL_BEFORE'],'sha256':mc['V12_POOL_OLD']},'failed_session':70628,'whole_preservation_required':True,'historical_canonical_identity_reasserted':False,'previous_pool31b_and_loop_migration_retained':copy.deepcopy(plan['historical_pool_source_migration'])}
count_review=ref(C/'persistent-string-promotion-v12-count-adjustment-independent-design-review-v1.json','8e39453415c1c902a895ad9daa618c7d057d1b294d71e7fb4cc2a22b9b1cebdc')
plan['accepted_design']['current_recipe_successor']='Exact V7 recipe with physical canonical809b; unchanged V11/V6 verifier through exact historical5167 view, retaining original31b and Loop5bad selectors. All694 current source reads remain unwrapped.'
plan['accepted_design']['generation6_and_direct_history']='Exactly70628 stopped proof,20696 timed archive,42707 stopped direct linux_job diagnostic and46293 successful direct linux_job diagnostic. Complete11jobs/585leaders/59controls; no fabricated outer or diagnostic-origin credit.'
plan['accepted_design']['static_and_runtime_authority']='Eight completed G6 archive/promotion descriptors are static provenance only. All18 source-plan and11 V7 recipe actual anchors remain null. Fresh root history/absence/physical boundary/one-shot gate remain runtime inputs.'
plan['accepted_design']['metadata_count']={'independent_design_review':count_review,'maximum_inputs':16384,'per_leaf_bytes':256*2**20,'aggregate_bytes':2*2**30,'all_generated_slot_reserves_preserved':True,'final_selected_physical_closure_still_required':True}
def put(value):
 assert type(value)is dict and set(value)=={'path','sha256'} and re.fullmatch('[0-9a-f]{64}',value['sha256']);plan['source_inputs'][value['path']]=value['sha256']
def descriptors(value):
 if type(value)is dict:
  if set(value)=={'path','sha256'} and type(value['path'])is str and type(value['sha256'])is str:yield value
  else:
   for x in value.values():yield from descriptors(x)
 elif type(value)in (list,tuple):
  for x in value:yield from descriptors(x)
for value in [oldplan_ref,recipe_ref,count_review,route_freeze,route_manifest,ref(H/'migration/component-freeze.json'),ref(H/'migration/component-manifest.json'),plan['historical_v6_pool_source_migration']['source'],plan['historical_v6_pool_source_migration']['retained_before'],plan['modules']['recovery'],*list(descriptors(mc)),*list(descriptors(hc))]:
 p=Path(value['path'])
 if p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt','.v'):put(value)
for key in ('producer','plan','pins','expected_request','concrete_recipe','source_delta','reuse_derivation','pending_source_substitution'):put(recipe[key])
for name,row in deps['modules'].items():assert row['sha256']==pins[name];put({'path':str(R/row['path']),'sha256':row['sha256']})
assert plan['source_inputs'][mc['V12_POOL_SOURCE']]==mc['V12_POOL_NEW'] and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
ppath=C/'persistent-string-promotion-launcher-candidate-v12.json';pbytes=encode(plan);psha=digest(pbytes)
outer_old=raw(E/'launch-persistent-string-promotion-actual-v11.py','f9cf4cf01a45b497a28a1de88deb114c8fd54e7895e44c3c75fe40c8ad266152').decode();outer=change(outer_old,oldmigration,migration)
outer=assignment(outer,'V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v12.json'");outer=assignment(outer,'V7_PLAN_SHA',repr(psha))
added='\n'+''.join('V12_'+k+'=Path('+repr(recipe['destinations'][v])+')\n'for k,v in [('BUILD','build'),('LOG','log'),('OUT','outer_evidence')])+'\n'
added+=part(outer_old,'v11_save').replace('def v11_save(','def v12_save(').replace('(V11_OUT/name)','(V12_OUT/name)')+'\n\n';outer=change(outer,'def v7_checked_frame(',added+'def v7_checked_frame(')
pre=part(outer,'preflight_v7');pre=change(pre,'persistent_string_promotion_recovery_source_plan_v11','persistent_string_promotion_recovery_source_plan_v12')
pre=change(pre,"    loop_provenance=v10_provenance(snapshot,history);pool_provenance=v11_pool_provenance(snapshot,history)\n    plan,recipe=v11_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance)","    loop_provenance=v10_provenance(snapshot,history)\n    new_pool_provenance=v12_pool_provenance(snapshot,history);pool_provenance=v12_prior_pool_provenance(snapshot,history)\n    plan,recipe=v12_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance)")
for name in ('BUILD','LOG','OUT'):pre=re.sub(r'\bV11_'+name+r'\b','V12_'+name,pre)
outer=function(outer,'preflight_v7',pre);main=part(outer,'main_v7')
for name in ('BUILD','LOG','OUT'):main=re.sub(r'\bV11_'+name+r'\b','V12_'+name,main)
main=re.sub(r'\bv11_save\(','v12_save(',main);outer=function(outer,'main_v7',main);opath=E/'launch-persistent-string-promotion-actual-v12.py';osha=digest(outer.encode())
guard_old=raw(E/'run-persistent-string-promotion-guard-v11.py','582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode();guard=change(guard_old,oldmigration,migration)
for name,value in [('V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v12.json'"),('V7_PLAN_SHA',repr(psha)),('V7_OUTER',"CLOUD/'evidence/launch-persistent-string-promotion-actual-v12.py'"),('V7_OUTER_SHA',repr(osha)),('V7_REVIEW',"CLOUD/'persistent-string-promotion-recovery-root-source-review-v12.json'"),('V7_MODULES',repr(plan['modules']))]:guard=assignment(guard,name,value)
authority=part(guard,'v7_source_authority');authority=change(authority,'persistent_string_promotion_recovery_root_source_review_v11','persistent_string_promotion_recovery_root_source_review_v12');guard=function(guard,'v7_source_authority',authority)
main=part(guard,'main_v7');main=change(main,'persistent_string_promotion_recovery_source_plan_v11','persistent_string_promotion_recovery_source_plan_v12')
main=change(main,"    loop_provenance=v10_provenance(probe,history);pool_provenance=v11_pool_provenance(probe,history)\n    historical_pool=V11PoolHistoricalSourceView(probe,'bound',pool_provenance)","    loop_provenance=v10_provenance(probe,history)\n    new_pool_provenance=v12_pool_provenance(probe,history);pool_provenance=v12_prior_pool_provenance(probe,history)\n    historical_new_pool=V12PoolHistoricalSourceView(probe,'bound',new_pool_provenance)\n    historical_pool=V11PoolHistoricalSourceView(historical_new_pool,'bound',pool_provenance)")
guard=function(guard,'main_v7',main);gpath=E/'run-persistent-string-promotion-guard-v12.py';gsha=digest(guard.encode());conservation={}
for label,before,after,functions,assignments in [('guard',guard_old,guard,{'v7_source_authority','main_v7'},{'V7_PLAN','V7_PLAN_SHA','V7_OUTER','V7_OUTER_SHA','V7_REVIEW','V7_MODULES'}),('outer',outer_old,outer,{'preflight_v7','main_v7'},{'V7_PLAN','V7_PLAN_SHA'})]:
 a,b=defs(before),defs(after);aa,bb=assigns(before),assigns(after)
 assert {n for n in a if a[n]!=b.get(n)}==functions and {n for n in aa if aa[n]!=bb.get(n)}==assignments
 assert set(a)<=set(b) and set(aa)<=set(bb) and all(b[k]==v for k,v in defs(oldmigration).items());assert after.count(migration)==1;ast.parse(after)
 conservation[label]={'changed_functions':sorted(functions),'changed_assignments':sorted(assignments),'unchanged_definitions':[n for n in a if a[n]==b[n]],'added_definitions':sorted(set(b)-set(a)),'old_v11_migration_definitions_unchanged':True,'complete_new_migration_fragment_byte_identical':True}
conservation.update(inputs_class_exact_count_peer_slice_sha256=digest(part(helper,'Inputs').encode()),source_input_declarations=len(plan['source_inputs']),all18_actual_anchors_null=True,all11_recipe_anchors_null=True,all694_current_source_declarations_updated=True,current_canonical_payloads_rehashed=False,runtime_prepare_scan_compiler_audit_executed=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
outputs={mpath:migration.encode(),hpath:helper.encode(),ppath:pbytes,opath:outer.encode(),gpath:guard.encode()}
for p in outputs:assert not p.exists(),str(p)
for p,b in outputs.items():
 with p.open('xb')as f:f.write(b)
raw(Path(__file__));result={'schema':'promotion_v12_inert_combined_source_generation_v1','plan':{'path':str(ppath),'sha256':psha},'guard':{'path':str(gpath),'sha256':gsha},'outer':{'path':str(opath),'sha256':osha},'migration':{'path':str(mpath),'sha256':digest(migration.encode())},'helper':plan['modules']['recovery'],'checked_source_metadata':checked,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for p,value in [(I/'source-generation.json',result),(I/'conservation.json',conservation)]:
 with p.open('xb')as f:f.write(encode(value))
print(json.dumps({k:v for k,v in result.items()if k!='checked_source_metadata'},sort_keys=True))
