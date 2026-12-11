"""Review only finite inert source metadata; never run the author generator."""
from pathlib import Path
import ast, copy, datetime, hashlib, json, shlex

R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-launch-source-v6'; OLD=E/'persistent-string-promotion-launch-source-v5'
OUT=E/'persistent-string-promotion-launch-independent-source-v6'
BEFORE='31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
AFTER='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
LOOP='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
MODULE='AguaLArenaPoolCopy0'; checked={}; checks={}; cache={}
def check(name,value):
    assert value,name
    checks[name]=True
def read(path,sha):
    p=Path(path)
    assert p.is_absolute() and str(p).startswith(str(R)+'/') and '..' not in p.parts
    raw=p.read_bytes()
    assert len(raw)<16*2**20,str(p)
    assert hashlib.sha256(raw).hexdigest()==sha,str(p)
    checked[str(p)]=sha;cache[str(p)]=raw
    return raw
def doc(path,sha):return json.loads(read(path,sha))
def byref(ref):return doc(ref['path'],ref['sha256'])
freeze=doc(H/'freeze.json','b07dd763cc9e06e928c5c5a7e92981405d9fd3271a82c7f52123ccb899a61f01')
manifest=byref(freeze['manifest'])
for p,s in manifest['checked_files'].items():read(p,s)
check('all_fourteen_frozen_packet_pins_exact',len(manifest['checked_files'])==14)
def held(name):return json.loads(cache[str(H/name)])
candidate=json.loads(cache[str(C/'persistent-string-promotion-launch-candidate-v6.json')])
plan=byref(candidate['plan']);pins=byref(candidate['pins'])
delta=held('source-delta.json');mapping=held('pending-source-substitution.json')
recipe=held('concrete-launch-recipe.json');request=held('expected-request.json');reuse=held('original583-reuse-derivation.json')
oldplan=byref(delta['old_plan']);oldpins=byref(delta['old_pins'])
oldrequest=doc(OLD/'expected-request.json','572bcdd53e6b7a6ed62b2f286c10d5ce5170cbc251e428852e8ae3f7a89dbeb5')
oldrecipe=doc(OLD/'concrete-launch-recipe.json','804e24ecceb48f776eabf310f3b8b7a169c3305ddf2c9b8c5b5bb2e314771a3e')
oldreuse=byref(reuse['prior_metadata']);origin=byref(reuse['original_origin_metadata'])
check('metadata_lineage_points_to_same_original_origin',oldreuse['prior_metadata']==reuse['original_origin_metadata'])
check('694_unique_modules_order_and_pins',len(plan['order'])==len(set(plan['order']))==len(plan['modules'])==len(pins)==plan['module_count']==694 and set(plan['order'])==set(plan['modules'])==set(pins))
check('6675_exact_edges',sum(map(lambda r:len(r['imports']),plan['modules'].values()))==6675)
expectedplan=copy.deepcopy(oldplan);expectedplan['modules'][MODULE]['sha256']=AFTER
expectedpins=dict(oldpins);expectedpins[MODULE]=AFTER
check('entire_plan_exact_V5_with_one_hash_substitution',plan==expectedplan)
check('entire_pinmap_exact_V5_with_one_hash_substitution',pins==expectedpins)
check('old_PoolCopy0_and_unchanged_Loop_pins',oldpins[MODULE]==oldplan['modules'][MODULE]['sha256']==BEFORE and pins['AguaLArenaPoolCopy0Loop']==LOOP==oldpins['AguaLArenaPoolCopy0Loop'])
seen=set()
for name in plan['order']:
    row=plan['modules'][name]
    assert set(row)=={'imports','path','sha256'}
    assert set(row['imports'])<=seen,name
    assert row['sha256']==pins[name]
    seen.add(name)
check('complete_graph_topological_and_pins_join',len(seen)==694)
read(mapping['candidate_source']['path'],mapping['candidate_source']['sha256'])
read(mapping['retained_before_source']['path'],mapping['retained_before_source']['sha256'])
repairfreeze=byref(mapping['repair_freeze'])
priorreview=doc(C/'pool-copy0-body-reduction-independent-source-review-v1.json','a3b56ba0ac557d67ef47cea5e3daf5d30d031e2db29f009c669bd906577ab49b')
check('candidate_is_exact_independently_reviewed_proof_only_pair',mapping['candidate_source']==priorreview['candidate'] and mapping['retained_before_source']==priorreview['before'] and mapping['candidate_source']['sha256']==AFTER)
check('pending_mapping_canonical_label_and_observed_old_pin',mapping['module']==MODULE and mapping['canonical_path']==str(R/'rocq/AguaLArenaPoolCopy0.v') and mapping['observed_canonical_sha256']==BEFORE and mapping['candidate_effective_sha256']==AFTER)
check('pending_mapping_has_no_runtime_authority',all(mapping[k] is False for k in ('canonical_promoted','current_canonical_matches_candidate_pins','ready','execution_authorization','proof_acceptance','full_port_complete')))
check('candidate_mapping_refs_are_consistent',candidate['pending_source_substitution']==recipe['pending_source_substitution']==manifest['pending_source_substitution']==freeze['pending_source_substitution']==delta['pending_source_substitution'])
check('no_failed_v4_or_v5_origin_reuse',all(candidate[k] is False for k in ('failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted')) and reuse['failed_v4_artifacts_reusable'] is False and reuse['failed_v5_artifacts_reusable'] is False)
reusable=set()
for name in plan['order']:
    row=plan['modules'][name];old=origin['origin_candidate_metadata'].get(name)
    if old and old['source_sha256']==row['sha256'] and set(old['imports'])==set(row['imports']) and set(row['imports'])<=reusable:reusable.add(name)
ordered=[n for n in plan['order'] if n in reusable];fresh=[n for n in plan['order'] if n not in reusable]
check('independent_original_metadata_reuse_closure_577',len(ordered)==577 and ordered==reuse['reuse_in_new_topological_order']==oldreuse['reuse_in_new_topological_order'])
check('independent_fresh_order_117',len(fresh)==117 and fresh==reuse['fresh_compile_in_order']==oldreuse['fresh_compile_in_order'])
check('both_repaired_sources_remain_fresh',MODULE in fresh and 'AguaLArenaPoolCopy0Loop' in fresh)
check('original583_certificate_identity_and_metadata_scope',reuse['original_partial583_certificate_sha256']==oldreuse['original_partial583_certificate_sha256']==request['partial_result_sha256'] and reuse['original_reviewed_modules']==583 and reuse['actual_origin_receipt_chain_replayed'] is False and reuse['current_original_artifact_bytes_rehashed'] is False)
expectedrequest=copy.deepcopy(oldrequest);expectedrequest.update(build='/workspace/.proof-native/linux-persistent-string-promotion-v6',plan=candidate['plan']['path'],source_pins=candidate['pins']['path'])
check('request_only_build_plan_pins_paths_changed',request==expectedrequest)
check('numeric_request_types_and_values_conserved',all(type(request[k]) is type(oldrequest[k]) is float and request[k]==oldrequest[k] for k in ('compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib')))
check('full_resource_contract_unchanged',candidate['resource_contract']==recipe['resource_contract']==request['resource_contract']==oldrecipe['resource_contract']==oldrequest['resource_contract'])
check('unchanged300second_compile_4GiB_7GiBreserve',request['compile_seconds']==300 and request['compile_rss_gib']==4 and request['reserve_gib']==7 and request['audit_seconds']==3600 and request['audit_rss_gib']==4)
argv=list(oldrecipe['producer_argv'])
for flag,value in [('--plan',candidate['plan']['path']),('--source-pins',candidate['pins']['path']),('--build',request['build'])]:argv[argv.index(flag)+1]=value
check('producer_argv_only_three_generation_paths_change',argv==recipe['producer_argv']==candidate['command_argv'])
expectedrecipe=copy.deepcopy(oldrecipe)
expectedrecipe.update(schema='persistent_string_promotion_v6_inert_recipe_v1',producer_argv=argv,producer_shell_rendering_for_review_only=shlex.join(argv),plan=candidate['plan'],pins=candidate['pins'],expected_request=candidate['expected_request'],fresh_build=request['build'],proposed_outer_log='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v6.log',proposed_outer_evidence=str(E/'persistent-string-promotion-actual-launch-v6'),proposed_boundary_outputs=str(E/'persistent-string-promotion-boundary-bindings-v6'),pending_source_substitution=candidate['pending_source_substitution'],current_canonical_matches_candidate_pins=False)
check('entire_recipe_has_only_declared_generation_and_mapping_delta',recipe==expectedrecipe)
check('producer_origin_and_python_identity_conserved',recipe['producer']==candidate['producer']==oldrecipe['producer'] and recipe['python_historical_identity']==oldrecipe['python_historical_identity'] and candidate['baseline_partial_result']=={'path':request['partial_result'],'sha256':request['partial_result_sha256']})
read(candidate['producer']['path'],candidate['producer']['sha256'])
check('minimum_admission_and_shared_lock_conserved',recipe['minimum_headroom_bytes']==oldrecipe['minimum_headroom_bytes']==11*2**30 and recipe['minimum_free_disk_bytes']==oldrecipe['minimum_free_disk_bytes']==4*2**30 and recipe['shared_proof_lock']==oldrecipe['shared_proof_lock']=='/workspace/.proof-linux/proof.lock')
check('execution_flags_false',all(candidate[k] is False for k in ('current_canonical_matches_candidate_pins','current_process_union_established','ready','compiler_launch_authorized','execution_authorization','proof_tools_executed','actual_job_started','proof_lock_acquired','proof_acceptance','full_port_complete')) and all(recipe[k] is False for k in ('ready','serial_slot_assigned','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','python_identity_rechecked_now','fresh_paths_inspected_or_created','outer_launcher_created')))
anchors={'v5_whole_generation_manifest','v5_preservation_collections','v5_independent_preservation_review','v5_root_preservation_disposition','canonical_promotion','complete_post_disposition_history','fresh_root_absence','independent_final_boundary_review','fresh_one_shot_gate','v6_guard_source_review','v6_outer_source_review'}
check('exact_eleven_actual_anchors_null',set(candidate['actual_anchors'])==anchors and all(v is None for v in candidate['actual_anchors'].values()))
check('all_consistent_counts_and_inert_top_flags',candidate['source_modules']==candidate['expected_recursive_kernel_modules']==manifest['module_count']==694 and candidate['import_edges']==manifest['import_edges']==6675 and candidate['expected_reuse']==manifest['original_baseline_reuse']==577 and candidate['expected_fresh']==manifest['fresh_compile_count']==117 and freeze['ready'] is False and manifest['ready'] is False)
authorchecks=held('source-checks.json')
check('author3522_checks_preserved_as_author_observations',authorchecks['check_count']==len(authorchecks['checks'])==3522 and all(v is True for v in authorchecks['checks'].values()) and authorchecks['current_canonical_matches_candidate_pins'] is False)
declared={row['path'] for row in oldplan['modules'].values() if Path(row['path']).is_absolute()}
expected_generated={str(Path('/workspace/.proof-native/linux-generated')/n) for n in ('AguaCheckerSourceData.v','AguaCheckerSourcePart040.v','AguaCheckerSourcePart041.v')}
check('external_source_scope_exactly_three_declared_v_files',declared==expected_generated)
observed=authorchecks['read_source_and_metadata_pins']
source_refs={str(Path(row['path']) if Path(row['path']).is_absolute() else R/row['path']):oldpins[n] for n,row in oldplan['modules'].items()}
check('all694_declared_author_source_hashes_match_V5_before_mapping',all(observed.get(p)==s for p,s in source_refs.items()) and len(source_refs)==694)
check('author_external_read_labels_only_declared_three',set(p for p in observed if not p.startswith(str(R)+'/'))==declared)
newsource=cache[str(H/'prepare.py')].decode();oldsource=cache[str(H/'prepare.attempt01.py')].decode()
nt=ast.parse(newsource);ot=ast.parse(oldsource)
nf={n.name:n for n in nt.body if isinstance(n,ast.FunctionDef)};of={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)}
check('generator_correction_preserves_all_other_functions',set(nf)==set(of) and all(ast.dump(nf[n],include_attributes=False)==ast.dump(of[n],include_attributes=False) for n in nf if n!='read'))
assigns={n.targets[0].id:n.value for n in nf['read'].body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
expression=compile(ast.Expression(assigns['allowed_generated']),'<exact-allowed-generated>','eval')
for p in sorted(declared):check('generated_scope_accepts:'+Path(p).name,eval(expression,{'Path':Path},{'p':Path(p),'declared_generated_sources':declared}) is True)
for i,p in enumerate(['/proc/self/status','/workspace/.proof-native/linux-generated/unlisted.v','/workspace/.proof-native/linux-generated/AguaCheckerSourceData.vo','/workspace/.proof-native/linux-generated/sub/AguaCheckerSourceData.v','/workspace/.proof-native/other/AguaCheckerSourceData.v','/workspace/.proof-native/linux-generated/../linux-generated/AguaCheckerSourceData.v']):
    check('generated_scope_rejects_lexical_case_'+str(i),eval(expression,{'Path':Path},{'p':Path(p),'declared_generated_sources':declared}) is False)
failed=held('attempt01-tool-collection.json');correction=held('attempt01-correction.json');success=held('source-tool-collection.json')
check('failed_attempt_exit1_preserved_exact_generated_source_refusal',failed['returned']['exit_code']==1 and 'AssertionError: source_or_metadata_path:/workspace/.proof-native/linux-generated/AguaCheckerSourceData.v' in failed['returned']['output'])
check('preserved_refusal_was_before_content_read_and_first_save',oldsource.index("check('source_or_metadata_path:")<oldsource.index('b=p.read_bytes()') and oldsource.index('for name in plan[\'order\']:')<oldsource.index("mapping=save("))
check('correction_pins_both_sources_and_failed_return',correction['corrected_source']['sha256']==checked[str(H/'prepare.py')] and correction['preserved_source']['sha256']==checked[str(H/'prepare.attempt01.py')] and correction['failure_collection']['sha256']==checked[str(H/'attempt01-tool-collection.json')])
successout=json.loads(success['returned']['output'])
check('author_success_return_exact_packet_descriptors',success['returned']['exit_code']==0 and successout['candidate']==manifest['candidate'] and successout['plan']==candidate['plan'] and successout['pins']==candidate['pins'] and successout['recipe']==candidate['concrete_recipe'] and successout['request']==candidate['expected_request'] and successout['pending_mapping']==candidate['pending_source_substitution'])
check('generator_has_no_runtime_execution_or_destination_probes',not any(isinstance(n,ast.Import) and any(a.name.split('.')[0] in ('subprocess','os','signal') for a in n.names) for n in ast.walk(nt)) and not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in ('stat','lstat','exists','is_file','is_dir','resolve','Popen','run','system','unlink','mkdir') for n in ast.walk(nt)))
check('generator_only_exclusive_json_output_writer',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='open' for n in ast.walk(nt))==1 and "Path(path).open('xb')" in newsource)
check('runtime_dependencies_explicitly_block_activation',len(candidate['runtime_dependencies'])==6 and 'V5' in candidate['runtime_dependencies'][0] and 'fresh' in candidate['runtime_dependencies'][4])
selfraw=Path(__file__).read_bytes();checked[str(Path(__file__))]=hashlib.sha256(selfraw).hexdigest()
report={'schema':'persistent_string_promotion_v6_independent_inert_source_review_v1','reviewer':'/root/v8_binder_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat().replace('+00:00','Z'),'candidate':manifest['candidate'],'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'module_count':694,'import_edges':6675,'original_baseline_reuse':577,'fresh_compile_count':117,'only_selected_source_change':{'module':MODULE,'before':BEFORE,'after':AFTER},'unchanged_Loop_sha256':LOOP,'actual_anchor_count':11,'actual_anchors_all_null':True,'source_scope':'Hashed finite source/control metadata and retained before/after repair source. Independently recomputed graph, source-map delta, and metadata-based reuse closure. Did not rerun author generator or rehash all 694 canonical source files; canonical31b status is the pinned author observation and root report, explicitly not a current physical admission claim. The three external generated source paths were tested lexically, not opened.','historical_scope':'Original583 metadata lineage preserved; no original compiled object, receipt chain, failed-generation build, archive or runtime binary read. V4 and V5 failed artifacts remain unusable as origins.','preserved_failure':'Author attempt01 d7eae5 exit1 refused the first exact generated source path before read_bytes and before output saves; immutable source and full return remain pinned. Narrow correction permits only the three .v paths declared by pinned V5 graph.','current_canonical_matches_candidate_pins':False,'source_candidate_compiled':False,'canonical_source_modified':False,'runtime_destinations_probed':False,'compiler_executed':False,'actual_job_started':False,'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
target=C/'persistent-string-promotion-launch-independent-source-review-v6.json';raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with target.open('xb') as f:f.write(raw)
print(json.dumps({'report':{'path':str(target),'sha256':hashlib.sha256(raw).hexdigest()},'check_count':len(checks),'checked_files':len(checked),'source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
