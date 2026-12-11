"""Generate inert V13 guard/outer/plan from frozen V12 and explicit source-only components."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v13';I=Path(__file__).parent;checked={}
def digest(b):return hashlib.sha256(b).hexdigest()
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt','.v')
 b=p.read_bytes();assert len(b)<=16*2**20; s=digest(b);assert h is None or h==s,(str(p),h,s);checked[str(p)]=s;return b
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
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id.startswith('V13_')]
 ns={'ROOT':str(R),'CLOUD':str(C),'E':str(E)};allowed=(ast.Constant,ast.Dict,ast.Set,ast.List,ast.Tuple,ast.Name,ast.Load,ast.BinOp,ast.Add,ast.UnaryOp,ast.USub)
 assert all(all(isinstance(x,allowed)for x in ast.walk(n.value))for n in nodes),'closed literal source constants only'
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<frozen V13 literals>','exec'),ns);return {n.targets[0].id:ns[n.targets[0].id]for n in nodes}
assert len(sys.argv)==2,'explicit frozen source descriptor parameters'
parameters_ref=ref(sys.argv[1]);parameters=doc(parameters_ref['path'],parameters_ref['sha256'])
assert set(parameters)=={'helper','helper_manifest','helper_freeze','helper_peer','provider_manifest','provider_freeze','provider_peer'}
for value in parameters.values():
 assert type(value)is dict and set(value)=={'path','sha256'}
 raw(value['path'],value['sha256'])
migration=raw(H/'migration/draft02/source_migration_v13.draft.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed').decode()
helper=raw(parameters['helper']['path'],parameters['helper']['sha256']).decode()
mf=doc(H/'migration/source-freeze.json','52bf7830f436eb9ed85f035e62fd5c8f6866890ca6af7926f8f840e3db9ccf4b');assert mf['selected_source']['sha256']==digest(migration.encode())
route_freeze=ref(H/'routes/source-freeze.json','0cbb1f4da058137a60a483b8f0c1102fe79d1ba91220428c2866fcee0b797ff1')
route_manifest=ref(H/'routes/source-manifest.json','47fc092e13af8b83035bd03089c2f45896e5e2271a15aa806df53ccfd105544c')
oldmigration=raw(E/'persistent-string-promotion-recovery-gate-source-v12/source_migration.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode()
assert migration.startswith(oldmigration) and all(defs(migration)[k]==v for k,v in defs(oldmigration).items())
assert digest(part(helper,'Inputs').encode())=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23'
oldplan_ref=ref(C/'persistent-string-promotion-launcher-candidate-v12.json','23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76');oldplan=doc(oldplan_ref['path'],oldplan_ref['sha256'])
recipe_ref=ref(C/'persistent-string-promotion-launch-candidate-v8.json','5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b');recipe=doc(recipe_ref['path'],recipe_ref['sha256'])
deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256']);mc=constants(migration);hc=constants(helper)
assert len(pins)==len(deps['modules'])==len(deps['order'])==694 and sum(len(x['imports'])for x in deps['modules'].values())==6675
assert pins['AguaLArenaNameStringPromotionPreparation']==mc['V13_PREP_NEW'] and pins['AguaLArenaPoolCopy0']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617' and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
mpath=H/'source_migration.py';hpath=H/'recovery_operational_v13.py'
plan=copy.deepcopy(oldplan);plan.update(schema='persistent_string_promotion_recovery_source_plan_v13',source_root_review_path=str(C/'persistent-string-promotion-recovery-root-source-review-v13.json'),source_root_review_schema='persistent_string_promotion_recovery_root_source_review_v13',current_recipe=recipe_ref,recipe=recipe_ref)
for key in ('command_argv','resource_contract','concrete_recipe'):plan[key]=recipe[key]
plan['destinations']={k:recipe['destinations'][k]for k in ('build','log','outer_evidence')};plan['expected_request_sha256']=recipe['expected_request']['sha256'];plan['modules']['recovery']={'path':str(hpath),'sha256':digest(helper.encode())}
plan['previous_static_provenance']=copy.deepcopy(plan['static_provenance']);plan['static_provenance']=mc['V13_STATIC_PROVENANCE']
plan['historical_v7_preparation_source_migration']={'source':{'path':str(mpath),'sha256':digest(migration.encode())},'canonical_path':mc['V13_PREP_SOURCE'],'old_sha256':mc['V13_PREP_OLD'],'current_sha256':mc['V13_PREP_NEW'],'retained_before':{'path':mc['V13_PREP_BEFORE'],'sha256':mc['V13_PREP_OLD']},'failed_session':48634,'whole_preservation_required':True,'historical_canonical_identity_reasserted':False,'previous_pool5167_pool31b_and_loop_migration_retained':copy.deepcopy(plan['historical_v6_pool_source_migration'])}
prefix_peer=ref(E/'persistent-string-promotion-generation7-completed-history-prefix-independent-v1/review.json','9b1a2ed6aade500ad5a46aa82bfe1a371df6b1fb1f3dae68f9196ecc60d2240c')
plan['accepted_design']['current_recipe_successor']='Exact V8 recipe with physical canonical Preparationce2fa; unchanged V12/V7 verifier through exact historical a7de Preparation view, retaining Pool809b current and historical5167/31b and Loop selectors. All694 current source reads remain unwrapped.'
plan['accepted_design']['generation7_history']='Exact failed48634 primitive positive syntax exit and archive87576. Complete13 source-prefix jobs/704 leaders/68 controls; no failed-generation or diagnostic-origin credit.'
plan['accepted_design']['static_and_runtime_authority']='Eight completed G7 archive/promotion descriptors are static provenance only. All18 source-plan and11 V8 recipe actual anchors remain null. Fresh root history/absence/physical boundary/one-shot gate remain runtime inputs.'
plan['accepted_design']['completed_prefix_independent_review']=prefix_peer
plan['accepted_design']['metadata_count']['final_selected_physical_closure_still_required']=True
representation_sources=hc['V13_REPRESENTATION_SOURCES']
policy=doc(representation_sources['policy']['path'],representation_sources['policy']['sha256'])
assert policy['schema']=='promotion_v13_closed_historical_representation_policy_v1' and policy['status']=='HELD_SOURCE_ONLY'
logical_wholes={p:v['whole']['sha256'] for p,v in policy['whole_representations'].items()}
assert logical_wholes=={str(E/'hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz'):'3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05',str(E/'hol-remaining100-success-preserved-v1/whole-successful-producer-and-auditor.tar.gz'):'d15b190d7c044fce204a8f98098e54c5a2d188a3f89912294ac73a829f993308'}
assert not (set(logical_wholes)&set(plan['source_inputs'])),'prior source controls cannot silently contain represented whole payloads'
plan['historical_representation']={'sources':representation_sources,'logical_whole_refs':logical_wholes,
 'source_clearance_context':parameters,'current694_and_original583_physical_reads_unchanged':True,
 'physical_file_limit':16384,'physical_leaf_byte_limit':256*2**20,'aggregate_byte_limit':2*2**30,
 'logical_evidence_obligations_removed':False,'current_identity_claimed_for_represented_inputs':False,
 'final_physical_closure_and_all_phase_allocation_checks_required':True,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
plan['accepted_design']['historical_representation']='Exact two HOL whole archives represented by all six authenticated ordered parts, and seven closed G7 digest-only maps after whole-archive verification. Every logical path/hash and all raw JSON reads preserved; current694/original583 remain physical. One shared owner, stage-specific allocation accounting, unchanged caps.'
plan['accepted_design']['actual_boundary_output_path']=str(E/'persistent-string-promotion-boundary-bindings-v10')
plan['accepted_design']['historical_v8_recipe_boundary_proposal_preserved']=True
def put(value):
 assert type(value)is dict and set(value)=={'path','sha256'} and re.fullmatch('[0-9a-f]{64}',value['sha256'])
 assert value['path'] not in logical_wholes,'logical historical whole cannot become physical source control'
 plan['source_inputs'][value['path']]=value['sha256']
def descriptors(value):
 if type(value)is dict:
  if set(value)=={'path','sha256'} and type(value['path'])is str and type(value['sha256'])is str:yield value
  else:
   for x in value.values():yield from descriptors(x)
 elif type(value)in (list,tuple):
  for x in value:yield from descriptors(x)
for value in [oldplan_ref,recipe_ref,prefix_peer,route_freeze,route_manifest,ref(H/'migration/source-freeze.json'),ref(H/'migration/source-manifest.json'),plan['historical_v7_preparation_source_migration']['source'],plan['historical_v7_preparation_source_migration']['retained_before'],plan['modules']['recovery'],*list(descriptors(mc)),*list(descriptors(hc))]:
 p=Path(value['path'])
 if value['path'] in logical_wholes:
  assert logical_wholes[value['path']]==value['sha256'],'exact historical whole declaration only'
 else:
  if p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt','.v'):put(value)
for value in [parameters_ref,*parameters.values(),*representation_sources.values()]:put(value)
for key in ('producer','plan','pins','expected_request','concrete_recipe','source_delta','reuse_derivation','pending_source_substitution'):put(recipe[key])
for name,row in deps['modules'].items():assert row['sha256']==pins[name];put({'path':str(R/row['path']),'sha256':row['sha256']})
assert plan['source_inputs'][mc['V13_PREP_SOURCE']]==mc['V13_PREP_NEW'] and len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
ppath=C/'persistent-string-promotion-launcher-candidate-v13.json';pbytes=encode(plan);psha=digest(pbytes)
outer_old=raw(E/'launch-persistent-string-promotion-actual-v12.py','1aee4d3e8ea081d71394db80b5a08da43dd9acf8cb6655990eedb6ee4c70d76d').decode();outer=change(outer_old,oldmigration,migration)
outer=assignment(outer,'V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v13.json'");outer=assignment(outer,'V7_PLAN_SHA',repr(psha))
added='\n'+''.join('V13_'+k+'=Path('+repr(recipe['destinations'][v])+')\n'for k,v in [('BUILD','build'),('LOG','log'),('OUT','outer_evidence')])+'\n'
added+=part(outer_old,'v12_save').replace('def v12_save(','def v13_save(').replace('(V12_OUT/name)','(V13_OUT/name)')+'\n\n';outer=change(outer,'def v7_checked_frame(',added+'def v7_checked_frame(')
pre=part(outer,'preflight_v7');pre=change(pre,'persistent_string_promotion_recovery_source_plan_v12','persistent_string_promotion_recovery_source_plan_v13')
pre=change(pre,"    plan,recipe=v12_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance)","    preparation_provenance=v13_preparation_provenance(snapshot,history)\n    plan,recipe=v13_verify_current_recipe(snapshot,v7plan,plan,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)")
for name in ('BUILD','LOG','OUT'):pre=re.sub(r'\bV12_'+name+r'\b','V13_'+name,pre)
outer=function(outer,'preflight_v7',pre);main=part(outer,'main_v7')
for name in ('BUILD','LOG','OUT'):main=re.sub(r'\bV12_'+name+r'\b','V13_'+name,main)
main=re.sub(r'\bv12_save\(','v13_save(',main);outer=function(outer,'main_v7',main);opath=E/'launch-persistent-string-promotion-actual-v13.py';osha=digest(outer.encode())
guard_old=raw(E/'run-persistent-string-promotion-guard-v12.py','0e19b3665e8c2aa3e6b050321dd0fd6f215cda582794e309c407abacd92ab3a5').decode();guard=change(guard_old,oldmigration,migration)
for name,value in [('V7_PLAN',"CLOUD/'persistent-string-promotion-launcher-candidate-v13.json'"),('V7_PLAN_SHA',repr(psha)),('V7_OUTER',"CLOUD/'evidence/launch-persistent-string-promotion-actual-v13.py'"),('V7_OUTER_SHA',repr(osha)),('V7_REVIEW',"CLOUD/'persistent-string-promotion-recovery-root-source-review-v13.json'"),('V7_MODULES',repr(plan['modules']))]:guard=assignment(guard,name,value)
authority=part(guard,'v7_source_authority');authority=change(authority,'persistent_string_promotion_recovery_root_source_review_v12','persistent_string_promotion_recovery_root_source_review_v13');guard=function(guard,'v7_source_authority',authority)
main=part(guard,'main_v7');main=change(main,'persistent_string_promotion_recovery_source_plan_v12','persistent_string_promotion_recovery_source_plan_v13')
main=change(main,"    historical_new_pool=V12PoolHistoricalSourceView(probe,'bound',new_pool_provenance)","    preparation_provenance=v13_preparation_provenance(probe,history)\n    historical_preparation=V13PreparationHistoricalSourceView(probe,'bound',preparation_provenance)\n    historical_new_pool=V12PoolHistoricalSourceView(historical_preparation,'bound',new_pool_provenance)")
guard=function(guard,'main_v7',main);gpath=E/'run-persistent-string-promotion-guard-v13.py';gsha=digest(guard.encode());conservation={}
for label,before,after,functions,assignments in [('guard',guard_old,guard,{'v7_source_authority','main_v7'},{'V7_PLAN','V7_PLAN_SHA','V7_OUTER','V7_OUTER_SHA','V7_REVIEW','V7_MODULES'}),('outer',outer_old,outer,{'preflight_v7','main_v7'},{'V7_PLAN','V7_PLAN_SHA'})]:
 a,b=defs(before),defs(after);aa,bb=assigns(before),assigns(after)
 assert {n for n in a if a[n]!=b.get(n)}==functions and {n for n in aa if aa[n]!=bb.get(n)}==assignments
 assert set(a)<=set(b) and set(aa)<=set(bb) and all(b[k]==v for k,v in defs(oldmigration).items());assert after.count(migration)==1;ast.parse(after)
 conservation[label]={'changed_functions':sorted(functions),'changed_assignments':sorted(assignments),'unchanged_definitions':[n for n in a if a[n]==b[n]],'added_definitions':sorted(set(b)-set(a)),'old_v12_migration_definitions_unchanged':True,'complete_new_migration_fragment_byte_identical':True}
conservation.update(inputs_class_exact_count_peer_slice_sha256=digest(part(helper,'Inputs').encode()),source_input_declarations=len(plan['source_inputs']),all18_actual_anchors_null=True,all11_recipe_anchors_null=True,all694_current_source_declarations_updated=True,current_canonical_payloads_rehashed=False,runtime_prepare_scan_compiler_audit_executed=False,execution_authorization=False,proof_acceptance=False,full_port_complete=False)
template=doc(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
assert len(template['argv'])==9 and template['argv'][8] is None
template['schema']='persistent_string_promotion_v13_guard_dispatch_template_v1'
template['guard']={'path':str(gpath),'sha256':gsha};template['outer']={'path':str(opath),'sha256':osha}
template['argv'][5]=str(gpath);template['argv'][6]=gsha
template['argv'][7]=str(E/'persistent-string-promotion-boundary-bindings-v10/root-one-shot-gate.json')
assert template['actual_gate']is None and template['actual_command_request']is None
outputs={mpath:migration.encode(),hpath:helper.encode(),ppath:pbytes,opath:outer.encode(),gpath:guard.encode(),H/'guard-command-template.json':encode(template)}
for p in outputs:assert not p.exists(),str(p)
for p,b in outputs.items():
 with p.open('xb')as f:f.write(b)
raw(Path(__file__));result={'schema':'promotion_v13_inert_combined_source_generation_v1','plan':{'path':str(ppath),'sha256':psha},'guard':{'path':str(gpath),'sha256':gsha},'outer':{'path':str(opath),'sha256':osha},'migration':{'path':str(mpath),'sha256':digest(migration.encode())},'helper':plan['modules']['recovery'],'checked_source_metadata':checked,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
for p,value in [(I/'source-generation.json',result),(I/'conservation.json',conservation)]:
 with p.open('xb')as f:f.write(encode(value))
print(json.dumps({k:v for k,v in result.items()if k!='checked_source_metadata'},sort_keys=True))
