from pathlib import Path
import ast,copy,hashlib,json,re,shlex,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-launch-source-v8';P=E/'persistent-string-promotion-launch-source-v7';O=H/'independent-review-v1'
M='AguaLArenaNameStringPromotionPreparation';OLD='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e';NEW='ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
checks=[];checked={};sizes={};cache={}
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def raw(p,expected=None):
 p=Path(p);s=p.lstat()
 if not(p.is_relative_to(R)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20):raise AssertionError('finite source/metadata input')
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
 if expected is not None:ck('pin '+str(p),h==expected)
 if str(p)in checked:ck('stable reread '+str(p),h==checked[str(p)])
 checked[str(p)]=h;sizes[str(p)]=len(b);cache[str(p)]=b;return b
def obj(p):return json.loads(cache[str(p)])
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def changed(a,b):return {k for k in set(a)|set(b)if k not in a or k not in b or a[k]!=b[k]}
def conserved(label,a,b,allowed):ck(label,changed(a,b)==set(allowed))
def join(desc):ck('descriptor join '+desc['path'],set(desc)=={'path','sha256'}and checked.get(desc['path'])==desc['sha256'])
raw(H/'manifest.json','ed9f7597221667b69067c46d6fb9d3a283cd09889b745c27fbd599b0fb842fc9');raw(H/'freeze.json','d3fc548ff60d241b16a0936232bba27be2279faba0c1500d2d498e0b893c3377');manifest=obj(H/'manifest.json');freeze=obj(H/'freeze.json')
ck('closed finite author manifest 33',manifest['file_count']==len(manifest['files'])==33)
for name,d in manifest['files'].items():
 ck('exact manifest descriptor '+name,set(d)=={'path','sha256','bytes'}and d['path']==name)
 b=raw(name,d['sha256']);ck('manifest byte count '+name,len(b)==d['bytes'])
join(freeze['manifest']);join(freeze['source_candidate'])
old=obj(C/'persistent-string-promotion-launch-candidate-v7.json');new=obj(C/'persistent-string-promotion-launch-candidate-v8.json');oldplan=obj(C/'persistent-string-promotion-linux-dependencies-v7.json');plan=obj(C/'persistent-string-promotion-linux-dependencies-v8.json');oldpins=obj(C/'persistent-string-promotion-linux-source-pins-v7.json');pins=obj(C/'persistent-string-promotion-linux-source-pins-v8.json')
request=obj(H/'expected-request.json');oldrequest=obj(P/'expected-request.json');recipe=obj(H/'concrete-launch-recipe.json');oldrecipe=obj(P/'concrete-launch-recipe.json');sub=obj(H/'pending-source-substitution.json');oldsub=obj(P/'pending-source-substitution.json');delta=obj(H/'source-delta.json');olddelta=obj(P/'source-delta.json');reuse=obj(H/'original583-reuse-derivation.json');oldreuse=obj(P/'original583-reuse-derivation.json');origin=obj(E/'persistent-string-promotion-launch-source-v4/original583-reuse-derivation.json')
for k in ['plan','pins','expected_request','concrete_recipe','pending_source_substitution','source_delta','reuse_derivation','source_generator_lineage']:join(new[k])
ck('candidate fixed exact hash',checked[str(C/'persistent-string-promotion-launch-candidate-v8.json')]=='5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b')
ck('exact sole module pin delta',set(oldpins)==set(pins)and changed(oldpins,pins)=={M}and oldpins[M]==OLD and pins[M]==NEW)
expected=copy.deepcopy(oldplan);expected['modules'][M]['sha256']=NEW
ck('entire plan differs only at preparation hash',plan==expected)
ck('694 modules and pins',plan['schema']==1 and plan['module_count']==len(plan['modules'])==len(pins)==694)
ck('6675 unchanged dependency edges',sum(len(x['imports'])for x in plan['modules'].values())==6675)
ck('eight unchanged targets and entire order',plan['targets']==oldplan['targets']and len(plan['targets'])==8 and plan['order']==oldplan['order'])
ck('all metadata source hashes agree with pins',all(row['sha256']==pins[n]for n,row in plan['modules'].items()))
ck('all694 unique modules occur exactly once in order',len(plan['order'])==len(set(plan['order']))==694 and set(plan['order'])==set(plan['modules']))
position={n:i for i,n in enumerate(plan['order'])}
ck('topological dependency ordering',all(dep in position and position[dep]<position[n]for n,row in plan['modules'].items()for dep in row['imports']))
reachable=set();pending=list(plan['targets'])
while pending:
 n=pending.pop()
 if n not in reachable:reachable.add(n);pending.extend(plan['modules'][n]['imports'])
ck('eight targets cover complete694 metadata closure',reachable==set(plan['modules']))
ck('prior Pool and Loop pins conserved',pins['AguaLArenaPoolCopy0']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'and pins['AguaLArenaPoolCopy0Loop']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')
join(reuse['original_origin_metadata']);ck('original583 and six exclusions',origin['original_reviewed_modules']==583 and len(origin['origin_candidate_metadata'])==577 and len(origin['excluded_original_modules'])==6)
eligible=origin['origin_candidate_metadata'];eligible_names={n for n,r in eligible.items()if n in plan['modules']and r['source_sha256']==pins[n]and r['imports']==plan['modules'][n]['imports']}
# Independently compute the greatest dependency-closed subset, then project into unchanged order.
closed=set(eligible_names)
while True:
 smaller={n for n in closed if set(plan['modules'][n]['imports'])<=closed}
 if smaller==closed:break
 closed=smaller
selected=[n for n in plan['order']if n in closed];fresh=[n for n in plan['order']if n not in closed]
ck('exact577 original metadata origins selected',len(selected)==577 and set(selected)<=set(eligible))
ck('exact117 fresh modules include preparation',len(fresh)==117 and M in fresh and M not in eligible)
ck('reuse list equals V7 and V8 exactly',selected==oldreuse['reuse_in_new_topological_order']==reuse['reuse_in_new_topological_order'])
ck('fresh list equals V7 and V8 exactly',fresh==oldreuse['fresh_compile_in_order']==reuse['fresh_compile_in_order'])
ck('reuse and fresh form disjoint694 partition',not(set(selected)&set(fresh))and set(selected)|set(fresh)==set(plan['modules']))
conserved('reuse record changes only generation provenance and explicit exclusions',oldreuse,reuse,['algorithm','diagnostic_artifacts_reusable','failed_v7_artifacts_reusable','prior_metadata','schema'])
ck('reuse predecessor and counts exact',reuse['prior_metadata']==old['reuse_derivation']and reuse['reuse_count']==577 and reuse['fresh_count']==117)
for generation in (4,5,6,7):ck('exclude failed generation '+str(generation),reuse['failed_v'+str(generation)+'_artifacts_reusable']is False and new['failed_v'+str(generation)+'_generation_reusable_or_accepted']is False)
ck('diagnostic objects excluded',reuse['diagnostic_artifacts_reusable']is False and new['diagnostic_artifacts_reusable_or_accepted']is False)
conserved('request changes only three paths',oldrequest,request,['build','plan','source_pins'])
expected_paths={'build':'/workspace/.proof-native/linux-persistent-string-promotion-v8','plan':str(C/'persistent-string-promotion-linux-dependencies-v8.json'),'source_pins':str(C/'persistent-string-promotion-linux-source-pins-v8.json')}
ck('request exact V8 paths',all(request[k]==v for k,v in expected_paths.items()))
argv=old['command_argv'][:]
for option,key in [('--build','build'),('--plan','plan'),('--source-pins','source_pins')]:
 ck('unique preserved producer option '+option,argv.count(option)==new['command_argv'].count(option)==1);argv[argv.index(option)+1]=expected_paths[key]
ck('producer argv exact three value replacements',new['command_argv']==argv and recipe['producer_argv']==argv)
ck('shell rendering is exact argv metadata',shlex.split(recipe['producer_shell_rendering_for_review_only'])==argv)
expected_dest={'boundary_outputs':str(E/'persistent-string-promotion-boundary-bindings-v8'),'build':expected_paths['build'],'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v8.log','outer_evidence':str(E/'persistent-string-promotion-actual-launch-v8')}
ck('four proposed V8 destinations exact',new['destinations']==expected_dest)
ck('destination paths all distinct from V7',all(v!=old['destinations'][k]for k,v in expected_dest.items()))
conserved('recipe unchanged beyond exact V8 binding fields',oldrecipe,recipe,['schema','expected_request','pending_source_substitution','pins','plan','producer_argv','producer_shell_rendering_for_review_only','fresh_build','proposed_boundary_outputs','proposed_outer_evidence','proposed_outer_log'])
ck('recipe destination joins',recipe['fresh_build']==expected_dest['build']and recipe['proposed_boundary_outputs']==expected_dest['boundary_outputs']and recipe['proposed_outer_evidence']==expected_dest['outer_evidence']and recipe['proposed_outer_log']==expected_dest['log'])
ck('recipe candidate binding joins',all(recipe[k]==new[k]for k in ['expected_request','pending_source_substitution','pins','plan','producer']))
ck('every resource policy and exact source exception unchanged',new['resource_contract']==old['resource_contract']==request['resource_contract']==oldrequest['resource_contract']==recipe['resource_contract']==oldrecipe['resource_contract'])
ck('shared proof lock unchanged',recipe['shared_proof_lock']==oldrecipe['shared_proof_lock']=='/workspace/.proof-linux/proof.lock')
ck('interpreter policy environment and admission thresholds unchanged',all(recipe[k]==oldrecipe[k]for k in ['python_historical_identity','python_identity_rechecked_now','root_must_check_python_at_launch','minimum_free_disk_bytes','minimum_headroom_bytes','environment','cwd']))
ck('sole original583 origin anchor preserved',new['baseline_partial_result']==old['baseline_partial_result']=={'path':'/workspace/.proof-native/linux-push-writer-partial583-v1/partial-result.json','sha256':'66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'}and request['partial_result']==new['baseline_partial_result']['path']and request['partial_result_sha256']==new['baseline_partial_result']['sha256'])
conserved('candidate changes only allowed inert replay fields',old,new,['actual_anchors','command_argv','concrete_recipe','destinations','diagnostic_artifacts_reusable_or_accepted','expected_request','failed_v7_generation_reusable_or_accepted','pending_source_substitution','pins','plan','reported_v6_progress','reported_v7_progress','reuse_derivation','runtime_dependencies','schema','source_delta','source_generator_lineage','status'])
anchor_names={'canonical_promotion','complete_post_disposition_history','fresh_one_shot_gate','fresh_root_absence','independent_final_boundary_review','v7_independent_preservation_review','v7_preservation_collections','v7_root_preservation_disposition','v7_whole_generation_manifest','v8_guard_source_review','v8_outer_source_review'}
ck('exact eleven unbound future anchors',set(new['actual_anchors'])==anchor_names and all(v is None for v in new['actual_anchors'].values()))
for k in ['ready','actual_job_started','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','current_canonical_matches_candidate_pins','current_process_union_established','proof_lock_acquired','proof_tools_executed']:ck('candidate authority false '+k,new[k]is False)
for k in ['ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','current_canonical_matches_candidate_pins','outer_launcher_created','fresh_paths_inspected_or_created','serial_slot_assigned']:ck('recipe remains inert '+k,recipe[k]is False)
conserved('pending substitution only reviewed Prep and pending fields',oldsub,sub,['candidate_effective_sha256','candidate_source','canonical_path','independent_syntax_source_review','module','observed_canonical_sha256','repair_freeze','retained_before_source','root_canonical_promotion_pending','root_syntax_source_review','schema','whole_failed_v7_preservation_pending'])
for k in ['candidate_source','independent_syntax_source_review','repair_freeze','retained_before_source','root_syntax_source_review']:join(sub[k])
ck('pending substitution has reviewed Prep identity',sub['module']==M and sub['candidate_effective_sha256']==NEW and sub['observed_canonical_sha256']==OLD and sub['canonical_path']==str(R/'rocq'/(M+'.v')))
ck('canonical and whole preservation remain explicitly pending',sub['whole_failed_v7_preservation_pending']is True and sub['root_canonical_promotion_pending']is True)
for k in ['canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready']:ck('substitution authority false '+k,sub[k]is False)
a=cache[sub['retained_before_source']['path']];b=cache[sub['candidate_source']['path']]
ck('current canonical is retained original in this bounded review',cache[sub['canonical_path']]==a and checked[sub['canonical_path']]==OLD)
ck('reviewed candidate still exact one-character edit',b==a[:6334]+b']'+a[6334:]and a[6334:6335]==b'.')
rootrepair=obj(sub['root_syntax_source_review']['path']);peerrepair=obj(sub['independent_syntax_source_review']['path'])
ck('root and independent source reviews join exact candidate',rootrepair['source_review_passed']is True and rootrepair['blocking_findings']==[]and rootrepair['candidate']==sub['candidate_source']and rootrepair['independent_review']==sub['independent_syntax_source_review']and rootrepair['compiler_checked']is False and peerrepair['source_only_review_passed']is True and peerrepair['compiler_checked']is False)
conserved('delta record changes only source and version descriptors',olddelta,delta,['new_pins','new_plan','new_source_sha256','old_pins','old_plan','old_source_sha256','only_changed_module','pending_source_substitution','schema','unchanged_PoolCopy0_sha256'])
ck('delta exact before after and module',delta['old_source_sha256']==OLD and delta['new_source_sha256']==NEW and delta['only_changed_module']==M and delta['new_pins']==new['pins']and delta['new_plan']==new['plan']and delta['old_pins']==old['pins']and delta['old_plan']==old['plan']and delta['pending_source_substitution']==new['pending_source_substitution'])
progress=new['reported_v7_progress'];join(progress['reported_by']);failure=obj(progress['reported_by']['path'])
ck('retained failure only progress metadata',progress=={'command_receipts':118,'completed':692,'failed_module':M,'failed_session':48634,'fresh_compiled':115,'kernel_audit_performed':False,'reported_by':ref(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json'),'reused_original':577})
ck('progress joins failure metadata',failure['actual_tool_session']==48634 and failure['actual_tool_terminal_exit_code']==1 and failure['compile_markers']==692 and failure['reuse_markers']==577 and failure['fresh_compile_markers']==115 and failure['failed_module']==M and failure['kernel_audit_performed']is False)
ck('new status remains pending preservation promotion dispatch',new['status']=='inert_pending_whole_V7_preservation_root_canonical_promotion_and_fresh_dispatch')
ck('future runtime obligations remain explicit six text requirements',len(new['runtime_dependencies'])==6 and all(type(x)is str for x in new['runtime_dependencies']))
# These source schemas remain inert; source review does not fill actual runtime obligations.
for value,schema in [(new,'persistent_string_promotion_v8_recovery_source_plan_v1'),(recipe,'persistent_string_promotion_v8_inert_recipe_v1'),(sub,'persistent_string_promotion_v8_pending_source_substitution_v1'),(delta,'persistent_string_promotion_v8_source_delta_v1'),(reuse,'persistent_string_promotion_v8_source_only_reuse_derivation_v1')]:ck('exact V8 schema '+schema,value['schema']==schema)
report=obj(H/'source-derivation.json');generation=obj(H/'source-generation-tool-return.json');terminal=json.loads(generation['tool_result']['output'])
ck('generation retained exit0 and exact candidate',generation['tool']=='exec_command'and generation['tool_result']['exit_code']==0 and generation['tool_result']['chunk_id']=='ca049d'and terminal['candidate']==ref(C/'persistent-string-promotion-launch-candidate-v8.json'))
ck('snapshot1484 and terminal1486 distinguished',len(report['checks'])==1484 and freeze['author_conservation_checks']==1484 and terminal['checks']==1486)
ck('all19 source derivation input pins authenticated',len(report['checked_files'])==19 and all(checked.get(p)==h for p,h in report['checked_files'].items()))
for k in ['all694_source_bytes_rehashed','native_payloads_or_generated_sources_read','canonical_source_modified','all_original_artifact_or_receipt_chains_replayed','new_runtime_history_constructed','new_guard_outer_gate_created','execution_authorization','proof_acceptance','full_port_complete']:ck('honest derivation scope '+k,report[k]is False)
ck('frozen packet remains source only pending later steps',freeze['independent_source_comparison_pending']is True and freeze['root_canonical_promotion_pending']is True and freeze['whole_v7_preservation_pending']is True and freeze['execution_authorization']is False)
# Static builder inspection only: production generator and producer are never imported or executed here.
builder=ast.parse(cache[str(H/'build-v8.py')].decode());imports=[]
for n in ast.walk(builder):
 if isinstance(n,ast.Import):imports.extend(x.name for x in n.names)
 elif isinstance(n,ast.ImportFrom):imports.append(n.module)
ck('builder imports only bounded metadata standard library modules',set(imports)=={'copy','hashlib','json','os','shlex','stat','pathlib'})
ck('builder has no compiler subprocess dynamic execution entrypoint calls',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in {'exec','eval','compile','__import__'}for n in ast.walk(builder)))
result={'schema':'persistent_string_promotion_v8_independent_source_review_v1','source_review_passed':True,'blocking_findings':[],'candidate':ref(C/'persistent-string-promotion-launch-candidate-v8.json'),'candidate_manifest':ref(H/'manifest.json'),'candidate_freeze':ref(H/'freeze.json'),'checked_files':checked,'checked_file_sizes':sizes,'finite_checked_file_count':len(checked),'checks':checks,'check_count':len(checks),'source_modules':694,'import_edges':6675,'targets':8,'expected_reuse':577,'expected_fresh':117,'only_changed_module':M,'original_metadata_reuse_recomputed':True,'original_metadata_algorithm':'Independent greatest dependency-closed subset of source/import-equal original583 metadata, then projected into the fixed topological order.','all694_source_bytes_rehashed':False,'all_original_artifact_or_receipt_chains_replayed':False,'native_payloads_read':False,'runtime_destinations_inspected':False,'generator_or_runtime_entrypoints_executed':False,'canonical_source_modified':False,'whole_failed_v7_preservation_verified':False,'canonical_promotion_verified':False,'runtime_boundary_or_gate_verified':False,'author_snapshot_check_count':1484,'author_terminal_check_count':1486,'scope':'Finite pinned source/metadata comparison only; one current canonical Preparation source and retained candidate bytes read. Source origin metadata recomputed, without native artifacts, original receipts, live processes, compiler, kernel, generator or runtime entrypoint execution. No all694 current-source rehash or runtime readiness claim.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'check_count':len(checks),'finite_checked_file_count':len(checked),'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size},'expected_reuse':577,'expected_fresh':117,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
