"""Prepare an inert V6 recipe with one explicit pending source substitution."""
import copy,hashlib,json,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-launch-source-v6';OLD=E/'persistent-string-promotion-launch-source-v5';REPAIR=E/'pool-copy0-body-reduction-repair-source-v1'
MODULE='AguaLArenaPoolCopy0';BEFORE='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280';AFTER='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d';LOOP='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
BUILD='/workspace/.proof-native/linux-persistent-string-promotion-v6';LOG='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v6.log';OUTER=str(E/'persistent-string-promotion-actual-launch-v6');DEST=str(E/'persistent-string-promotion-boundary-bindings-v6')
checks={};read_pins={};declared_generated_sources=set()
def check(name,value):
    checks[name]=bool(value);assert value,name
def read(path,expected=None):
    p=Path(path);allowed_repo=str(p).startswith(str(R)+'/') and p.suffix in ('.v','.py','.json')
    allowed_generated=str(p)in declared_generated_sources and p.parent==Path('/workspace/.proof-native/linux-generated')and p.suffix=='.v'
    check('source_or_metadata_path:'+str(p),allowed_repo or allowed_generated)
    b=p.read_bytes();check('bounded:'+str(p),len(b)<=16*2**20);sha=hashlib.sha256(b).hexdigest()
    if expected is not None:check('pin:'+str(p),sha==expected)
    read_pins[str(p)]=sha;return b
def doc(path,sha=None):return json.loads(read(path,sha))
def ref(path):return {'path':str(path),'sha256':read_pins[str(path)]}
def save(path,value):
    b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with Path(path).open('xb')as f:f.write(b)
    return {'path':str(path),'sha256':hashlib.sha256(b).hexdigest()}
old_plan_path=C/'persistent-string-promotion-linux-dependencies-v5.json';old_pins_path=C/'persistent-string-promotion-linux-source-pins-v5.json'
old_plan=doc(old_plan_path,'f405407f508090cecbbdcd94c01c052e663222524cd2d63da95a00592f0132c2');old_pins=doc(old_pins_path,'827d45ea36a0ad1384e2df0fc32bd165feccaa9c39901b012d60208c8d541212')
declared_generated_sources={row['path']for row in old_plan['modules'].values()if Path(row['path']).parent==Path('/workspace/.proof-native/linux-generated')and Path(row['path']).suffix=='.v'}
read(OLD/'prepare.py','8e59bf9bf71518a05492dc023484b9b76866b1cbb55021565bb95c8921932d02')
repair_freeze=doc(REPAIR/'freeze.json','bed6fad49f0f8c02e127367d553e7bc7992e2d912d5881698740a3b069503594')
candidate_source=REPAIR/'after'/f'{MODULE}.v';before_source=REPAIR/'before'/f'{MODULE}.v'
candidate_bytes=read(candidate_source,AFTER);before_bytes=read(before_source,BEFORE)
check('frozen_repair_source_pair',repair_freeze['files'][str(candidate_source)]==AFTER and repair_freeze['files'][str(before_source)]==BEFORE)
plan=copy.deepcopy(old_plan);pins=copy.deepcopy(old_pins)
check('original_PoolCopy0_pin',plan['modules'][MODULE]['sha256']==pins[MODULE]==BEFORE)
plan['modules'][MODULE]['sha256']=AFTER;pins[MODULE]=AFTER
check('694_modules_preserved',plan['module_count']==len(plan['order'])==len(plan['modules'])==len(pins)==694)
check('6675_import_edges_preserved',sum(len(row['imports'])for row in plan['modules'].values())==6675)
check('only_PoolCopy0_record_changed',[n for n in old_plan['modules']if old_plan['modules'][n]!=plan['modules'][n]]==[MODULE])
check('only_PoolCopy0_pin_changed',[n for n in old_pins if old_pins[n]!=pins[n]]==[MODULE])
check('dependency_order_and_all_other_plan_fields_unchanged',{k:v for k,v in plan.items()if k!='modules'}=={k:v for k,v in old_plan.items()if k!='modules'})
seen=set();source_bytes=0;effective_bytes=0
for name in plan['order']:
    row=plan['modules'][name];check('topology:'+name,set(row['imports'])<=seen);seen.add(name)
    path=Path(row['path']);path=path if path.is_absolute()else R/path
    b=read(path,old_pins[name]);source_bytes+=len(b)
    chosen=candidate_bytes if name==MODULE else b;effective_bytes+=len(chosen)
    check('draft_effective_source_via_explicit_pending_mapping:'+name,hashlib.sha256(chosen).hexdigest()==row['sha256']==pins[name])
check('canonical_PoolCopy0_still_before',hashlib.sha256((R/'rocq'/f'{MODULE}.v').read_bytes()).hexdigest()==BEFORE)
check('canonical_Loop_9b_unchanged',old_pins['AguaLArenaPoolCopy0Loop']==pins['AguaLArenaPoolCopy0Loop']==LOOP)
check('draft_pins_are_not_current_canonical_pins',old_pins!=pins)
mapping=save(H/'pending-source-substitution.json',{'schema':'persistent_string_promotion_v6_pending_source_substitution_v1','module':MODULE,'canonical_path':str(R/'rocq'/f'{MODULE}.v'),'observed_canonical_sha256':BEFORE,
 'retained_before_source':ref(before_source),'candidate_source':ref(candidate_source),'candidate_effective_sha256':AFTER,'repair_freeze':ref(REPAIR/'freeze.json'),
 'scope':'Only an inert draft source selection; this record does not substitute source bytes for runtime identity validation or authorize promotion.',
 'canonical_promoted':False,'current_canonical_matches_candidate_pins':False,'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
old_reuse=doc(OLD/'original583-reuse-derivation.json','4f025299153c293198d84de40c4e43ec797f03c49d7d80144a52c1340ef2b7e5')
origin_ref=old_reuse['prior_metadata'];origin_reuse=doc(origin_ref['path'],origin_ref['sha256']);origin=origin_reuse['origin_candidate_metadata'];reusable=set()
for name in plan['order']:
    row,prior=plan['modules'][name],origin.get(name)
    if prior and prior['source_sha256']==row['sha256']and set(prior['imports'])==set(row['imports'])and set(row['imports'])<=reusable:reusable.add(name)
fresh=[n for n in plan['order']if n not in reusable]
check('exact_original577_reuse',len(reusable)==577 and [n for n in plan['order']if n in reusable]==old_reuse['reuse_in_new_topological_order'])
check('exact117_fresh',len(fresh)==117 and fresh==old_reuse['fresh_compile_in_order'])
check('both_repaired_modules_remain_fresh',MODULE in fresh and 'AguaLArenaPoolCopy0Loop'in fresh)
plan_ref=save(C/'persistent-string-promotion-linux-dependencies-v6.json',plan);pins_ref=save(C/'persistent-string-promotion-linux-source-pins-v6.json',pins)
old_request=doc(OLD/'expected-request.json','572bcdd53e6b7a6ed62b2f286c10d5ce5170cbc251e428852e8ae3f7a89dbeb5');request=copy.deepcopy(old_request)
request.update(build=BUILD,plan=plan_ref['path'],source_pins=pins_ref['path'])
check('only_three_request_paths_changed',{k for k in request if request[k]!=old_request[k]}=={'build','plan','source_pins'})
check('resource_contract_identical',request['resource_contract']==old_request['resource_contract'])
check('numeric_argument_types_and_values_unchanged',all(type(request[k])is float and request[k]==old_request[k]for k in ['compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib']))
request_ref=save(H/'expected-request.json',request)
old_recipe=doc(OLD/'concrete-launch-recipe.json','804e24ecceb48f776eabf310f3b8b7a169c3305ddf2c9b8c5b5bb2e314771a3e');argv=list(old_recipe['producer_argv'])
for flag,value in [('--plan',plan_ref['path']),('--source-pins',pins_ref['path']),('--build',BUILD)]:argv[argv.index(flag)+1]=value
read(C/'rocq_extend_partial_v3.py','0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417');producer=ref(C/'rocq_extend_partial_v3.py')
check('producer_unchanged',producer==old_recipe['producer'])
recipe=copy.deepcopy(old_recipe);recipe.update(schema='persistent_string_promotion_v6_inert_recipe_v1',producer_argv=argv,producer_shell_rendering_for_review_only=shlex.join(argv),plan=plan_ref,pins=pins_ref,expected_request=request_ref,
 fresh_build=BUILD,proposed_outer_log=LOG,proposed_outer_evidence=OUTER,proposed_boundary_outputs=DEST,pending_source_substitution=mapping,current_canonical_matches_candidate_pins=False)
check('resource_limits_and_runtime_guards_unchanged',all(recipe[k]==old_recipe[k]for k in ['resource_contract','minimum_headroom_bytes','minimum_free_disk_bytes','shared_proof_lock','python_historical_identity']))
check('recipe_remains_inert',all(recipe[k]is False for k in ['ready','serial_slot_assigned','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete']))
recipe_ref=save(H/'concrete-launch-recipe.json',recipe)
reuse_ref=save(H/'original583-reuse-derivation.json',{'schema':'persistent_string_promotion_v6_source_only_reuse_derivation_v1','prior_metadata':ref(OLD/'original583-reuse-derivation.json'),'original_origin_metadata':origin_ref,
 'original_partial583_certificate_sha256':old_reuse['original_partial583_certificate_sha256'],'original_reviewed_modules':583,'reuse_count':577,'fresh_count':117,
 'reuse_in_new_topological_order':[n for n in plan['order']if n in reusable],'fresh_compile_in_order':fresh,'algorithm':'Same source/import equality and dependency-closed selection as V5, evaluated only over original583 metadata and pending candidate source hashes.',
 'failed_v4_artifacts_reusable':False,'failed_v5_artifacts_reusable':False,'actual_origin_receipt_chain_replayed':False,'current_original_artifact_bytes_rehashed':False,'proof_acceptance':False,'full_port_complete':False})
delta_ref=save(H/'source-delta.json',{'schema':'persistent_string_promotion_v6_source_delta_v1','old_plan':ref(old_plan_path),'old_pins':ref(old_pins_path),'new_plan':plan_ref,'new_pins':pins_ref,
 'only_changed_module':MODULE,'old_source_sha256':BEFORE,'new_source_sha256':AFTER,'pending_source_substitution':mapping,'unchanged_Loop_sha256':LOOP,'module_count':694,'import_edges':6675,
 'canonical_source_replaced':False,'current_canonical_matches_candidate_pins':False,'all_other_source_hashes_and_imports_unchanged':True,'proof_acceptance':False,'full_port_complete':False})
candidate={'schema':'persistent_string_promotion_v6_recovery_source_plan_v1','status':'inert_pending_V5_whole_preservation_canonical_promotion_and_fresh_dispatch',
 'source_generator_lineage':ref(OLD/'prepare.py'),'plan':plan_ref,'pins':pins_ref,'concrete_recipe':recipe_ref,'expected_request':request_ref,'command_argv':argv,'producer':producer,'source_delta':delta_ref,'reuse_derivation':reuse_ref,'pending_source_substitution':mapping,
 'source_modules':694,'import_edges':6675,'expected_reuse':577,'expected_fresh':117,'expected_recursive_kernel_modules':694,'resource_contract':request['resource_contract'],
 'destinations':{'build':BUILD,'log':LOG,'outer_evidence':OUTER,'boundary_outputs':DEST},'baseline_partial_result':{'path':request['partial_result'],'sha256':request['partial_result_sha256']},
 'failed_v4_generation_reusable_or_accepted':False,'failed_v5_generation_reusable_or_accepted':False,
 'reported_v5_progress':{'reported_by':'root','completed':689,'reused_original':577,'fresh_compiled':112,'failed_module':MODULE,'failed_session':73700,'terminal_chunk':'b0f3c5','kernel_audit_performed':False},
 'actual_anchors':{k:None for k in ['v5_whole_generation_manifest','v5_preservation_collections','v5_independent_preservation_review','v5_root_preservation_disposition','canonical_promotion','complete_post_disposition_history','fresh_root_absence','independent_final_boundary_review','fresh_one_shot_gate','v6_guard_source_review','v6_outer_source_review']},
 'runtime_dependencies':['Preserve the entire failed V5 generation73700 and obtain independently reviewed root unusable-as-origin disposition before canonical source promotion.','Obtain root and independent source clearance, promote only PoolCopy0 candidate51671305, preserve Loop9b, and verify all694 current canonical hashes against V6 pins.','Extend complete actual history with every V5 proof/preservation/intervening job and all receipts/controls; source-only drafts do not establish the future process union.','Retarget the existing reviewed guard/outer/materializer boundary to the V6 recipe and fresh destinations without weakening validators, resource guards or shared lock.','Perform complete physical input capture, fresh whole-group/control absence, independent actual boundary review and a fresh root one-shot gate.','Revalidate the original583 origin lineage, reuse exactly577 original modules, compile117 fresh modules, perform both coqdep passes and recursive kernel audit694 through the reviewed guarded producer.'],
 'current_canonical_matches_candidate_pins':False,'current_process_union_established':False,'ready':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_tools_executed':False,'actual_job_started':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
candidate_ref=save(C/'persistent-string-promotion-launch-candidate-v6.json',candidate)
report=save(H/'source-checks.json',{'schema':'persistent_string_promotion_v6_source_preparation_checks_v1','check_count':len(checks),'all_passed':all(checks.values()),'checks':checks,'source_bytes_checked':source_bytes,'draft_effective_source_bytes':effective_bytes,'candidate':candidate_ref,'read_source_and_metadata_pins':read_pins,
 'current_canonical_matches_candidate_pins':False,'pending_mapping_used_only_for_draft_checks':True,'canonical_source_modified':False,'no_runtime_origin_artifact_or_archive_read':True,'no_runtime_destination_probe':True,'no_process_scan':True,'no_compiler_or_job_launched':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate_ref,'plan':plan_ref,'pins':pins_ref,'recipe':recipe_ref,'request':request_ref,'pending_mapping':mapping,'checks':report,'check_count':len(checks),'ready':False,'current_canonical_matches_candidate_pins':False,'proof_acceptance':False,'full_port_complete':False},indent=2))
