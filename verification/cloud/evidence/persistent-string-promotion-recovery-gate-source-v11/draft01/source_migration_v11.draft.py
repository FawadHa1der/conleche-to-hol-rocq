"""Exact source-only V10 migration fragment, embedded in guard and outer.

No filesystem/process access. Callers supply their existing authenticated reader.
The historical view never writes observations or changes canonical input maps.
"""
V10_OLD_SOURCE='/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0Loop.v'
V10_BEFORE_SOURCE='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'
V10_OLD_SHA='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
V10_NEW_SHA='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
V10_FAILED_BUILD_SOURCE='/workspace/.proof-native/linux-persistent-string-promotion-v4/AguaLArenaPoolCopy0Loop.v'
V10_MANIFEST='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v4/archive-manifest.json'
V10_INCIDENT={'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation4-independent-fixture-incident-root-v1.json','sha256':'04b3692973e7068bc8aabac855d77ea500c0c4288fa5ee7d5e031e3c07af6f73'}

def v10_ref(value):
    require(type(value)is dict and set(value)=={'path','sha256'} and type(value['path'])is str and
            Path(value['path']).is_absolute() and str(Path(value['path']))==value['path'] and
            '..' not in Path(value['path']).parts and type(value['sha256'])is str and
            re.fullmatch('[0-9a-f]{64}',value['sha256'])is not None,'V10 exact canonical descriptor')
    return value

def v10_doc(reader,value):
    value=v10_ref(value);return reader.json(value['path'],value['sha256'])

def v10_rejected_fixture(reader,history):
    value=v10_doc(reader,V10_INCIDENT)
    require(value['schema']=='generation4_independent_fixture_scope_incident_root_disposition_v1' and value['issuer']=='root' and
            type(value['actual_tool_session'])is int and value['actual_tool_session']==17581 and
            value['actual_terminal_chunk']=='df5bad' and type(value['actual_terminal_exit_code'])is int and
            value['actual_terminal_exit_code']==1 and value['actual_tool_return_collected']is True,'V10 retained rejected fixture identity')
    for key in ('authorized_source_only_scope_respected','subprocess_fork_or_thread_created_by_fixture','production_worker_main_invoked',
                'ordinary_linux_job_receipt_available','pid_or_group_identity_available','fabricated_process_identity',
                'original_source_or_build_mutated_by_reviewed_fixture','temporary_archive_retained','actual_preservation_accepted','proof_acceptance','full_port_complete'):
        require(value[key]is False,'V10 rejected fixture cannot gain command/proof authority')
    require(all(j.get('session_id')!=17581 for j in history['jobs']),'V10 rejected fixture cannot become a fabricated command job')
    controls=value['checked_source_and_failure_records']
    require(type(controls)is list and len(controls)==4,'V10 complete retained rejected fixture controls')
    for ref in controls:
        ref=v10_ref(ref)
        if hasattr(reader,'file'):reader.file(ref['path'],ref['sha256'])
        else:reader.bind(ref['path'],ref['sha256'],retain=False)

def v10_provenance(reader,history):
    """Require retained archive provenance before any old source redirection.

    This is an additional source-membership check. The complete unchanged
    later_history predicate still validates every job, receipt and preservation
    review; this function is never substituted for it.
    """
    require(type(history)is dict and type(history.get('jobs'))is list,'V10 explicit retained job history')
    v10_rejected_fixture(reader,history)
    jobs=[j for j in history['jobs'] if type(j)is dict and type(j.get('session_id'))is int and j['session_id']==35992]
    require(len(jobs)==1,'V10 exact failed V4 session required')
    job=jobs[0]
    require(job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1 and
            job['actual_command_count']==113 and type(job['actual_command_count'])is int and
            type(job['receipt_refs'])is list and len(job['receipt_refs'])==113 and
            job['all_command_receipts_listed']is True,'V10 complete failed V4 command history')
    record=v10_doc(reader,job['preservation'])
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==35992 and
            same_json(record['failed_collection'],job['collection']),'V10 failed generation preservation identity')
    for key in ('whole_generation_preserved','originals_unchanged'):require(record[key]is True,'V10 preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(record[key]is False,'V10 preservation cannot grant origin/proof authority')
    manifest_ref=v10_ref(record['whole_generation_manifest']);require(manifest_ref['path']==V10_MANIFEST,'V10 fixed whole V4 manifest path')
    manifest=v10_doc(reader,manifest_ref)
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v4' and
            type(manifest['outer_session'])is int and manifest['outer_session']==35992 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V10_OLD_SHA,'V10 archived failed source identity')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V10 archived generation incomplete')
    for key in ('usable_as_origin','kernel_executed','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V10 archived generation widens authority')
    archive=manifest['archive'];require(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and
            type(archive['bytes'])is int and archive['bytes']>0,'V10 whole archive descriptor')
    archive_ref=v10_ref({k:archive[k]for k in ('path','sha256')})
    parent=Path(V10_MANIFEST).parent
    require(archive_ref['path']==str(parent/'whole-failed-generation.tar.gz'),'V10 whole archive path')
    before_ref={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
    after_ref={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
    before=v10_doc(reader,before_ref);after=v10_doc(reader,after_ref)
    require(same_json(before,after),'V10 whole generation inventory changed')
    for name,path in [('generation/AguaLArenaPoolCopy0Loop.v',V10_FAILED_BUILD_SOURCE),
                      ('controls/'+V10_OLD_SOURCE.lstrip('/'),V10_OLD_SOURCE)]:
        row=before.get(name)
        require(type(row)is dict and row.get('path')==path and row.get('kind')=='file' and
                row.get('sha256')==V10_OLD_SHA,'V10 missing exact historical source member')
    require(type(manifest['pins'])is dict and manifest['pins'].get(V10_OLD_SOURCE)==V10_OLD_SHA and
            manifest['pins'].get(V10_FAILED_BUILD_SOURCE)==V10_OLD_SHA,'V10 manifest omits historical source pins')
    review=v10_doc(reader,record['independent_review'])
    require(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root' and
            same_json(review['whole_generation_manifest'],manifest_ref) and same_json(review['failed_collection'],job['collection']) and
            same_json(review['blocking_findings'],[]),'V10 independent preservation provenance')
    for key in ('whole_generation_preserved','originals_unchanged'):require(review[key]is True,'V10 independent preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(review[key]is False,'V10 independent preservation scope')
    require(type(review['checked_files'])is dict and all(review['checked_files'].get(v['path'])==v['sha256']
            for v in (manifest_ref,archive_ref,before_ref,after_ref)),'V10 preservation review omits archive/inventory provenance')
    return {'schema':'persistent_string_promotion_v10_historical_source_provenance_v1',
            'manifest':manifest_ref,'archive':archive_ref,
            'before_source':{'path':V10_BEFORE_SOURCE,'sha256':V10_OLD_SHA}}

class V10HistoricalSourceView:
    """One historical expected-digest substitution, never a physical alias."""
    def __init__(self,reader,mode,provenance):
        require(mode in ('bound','snapshot'),'V10 explicit reader interface')
        require(type(provenance)is dict and set(provenance)=={'schema','manifest','archive','before_source'} and
                provenance['schema']=='persistent_string_promotion_v10_historical_source_provenance_v1' and
                same_json(provenance['before_source'],{'path':V10_BEFORE_SOURCE,'sha256':V10_OLD_SHA}) and
                v10_ref(provenance['manifest'])['path']==V10_MANIFEST and
                v10_ref(provenance['archive'])['path']==str(Path(V10_MANIFEST).parent/'whole-failed-generation.tar.gz'),
                'V10 exact archived historical-source provenance required')
        self.reader=reader;self.mode=mode
        self.file(V10_BEFORE_SOURCE,V10_OLD_SHA)
        self.file(provenance['archive']['path'],provenance['archive']['sha256'])
    def selected(self,path,digest):
        path=str(path)
        if path==V10_OLD_SOURCE:
            require(digest==V10_OLD_SHA and type(digest)is str,'V10 historical source requires exact old digest')
            return V10_BEFORE_SOURCE
        require(path!=V10_BEFORE_SOURCE or digest==V10_OLD_SHA,'V10 retained source digest differs')
        return path
    def file(self,path,digest=None):
        selected=self.selected(path,digest)
        if self.mode=='bound':self.reader.bind(selected,digest,retain=False);return digest
        return self.reader.file(selected,digest)
    def bind(self,path,digest,retain=True,gate=False):
        require(self.mode=='bound' and gate is False,'V10 historical view only supports ordinary bound inputs')
        return self.reader.bind(self.selected(path,digest),digest,retain=retain,gate=False)
    def json(self,path,digest=None):return self.reader.json(self.selected(path,digest),digest)
    def descriptor(self,value):value=v10_ref(value);return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'V10 explicit historical map')
        for path,digest in values.items():self.file(path,digest)

def v10_current_plan(historical,recovery,recipe):
    """Only current source/recipe fields change; predecessor evidence is preserved."""
    require(same_json(recovery['recipe'],recovery['current_recipe']) and
            recipe['schema']=='persistent_string_promotion_v5_recovery_source_plan_v1','V10 fixed V5 recipe')
    answer=dict(historical)
    answer.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],
        command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],
        build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],
        outer_evidence=recipe['destinations']['outer_evidence'])
    require(same_json(answer['resource_contract'],recipe['resource_contract']) and
            answer['driver_sha256']==recipe['producer']['sha256'] and
            answer['partial_certificate_sha256']==recipe['baseline_partial_result']['sha256'] and
            answer['expected_reuse']==recipe['expected_reuse']==577 and
            answer['expected_fresh']==recipe['expected_fresh']==117,'V10 preserved producer/origin/resources')
    return answer

def v10_verify_current_recipe(snapshot,recovery,historical,provenance):
    """Run the entire old recipe predicate on explicit retained history, then V5."""
    old=verify_recipe(V10HistoricalSourceView(snapshot,'snapshot',provenance),historical)
    recipe=v10_doc(snapshot,recovery['current_recipe']);current=v10_current_plan(historical,recovery,recipe)
    concrete=v10_doc(snapshot,recipe['concrete_recipe']);request=v10_doc(snapshot,recipe['expected_request'])
    for record in (recipe,concrete):
        for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready'):
            require(record[key]is False,'V10 source recipe cannot authorize runtime')
    for key in ('actual_job_started','proof_tools_executed','proof_lock_acquired','failed_v4_generation_reusable_or_accepted'):
        require(recipe[key]is False,'V10 V5 recipe widens historical/runtime scope')
    require(type(recipe['actual_anchors'])is dict and len(recipe['actual_anchors'])==10 and
            all(v is None for v in recipe['actual_anchors'].values()),'V10 future actual anchors must remain null')
    for key in ('source_modules','expected_recursive_kernel_modules'):require(type(recipe[key])is int and recipe[key]==694,'V10 module closure')
    require(type(recipe['import_edges'])is int and recipe['import_edges']==6675,'V10 import closure')
    require(concrete['schema']=='persistent_string_promotion_v5_inert_recipe_v1' and concrete['cwd']==str(ROOT) and
            same_json(concrete['producer_argv'],recipe['command_argv']) and same_json(concrete['resource_contract'],historical['resource_contract']) and
            same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and
            same_json(concrete['python_historical_identity'],old['python']),'V10 concrete recipe contract')
    for key in ('serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created','python_identity_rechecked_now'):
        require(concrete[key]is False,'V10 inert concrete recipe')
    for key in ('producer','plan','pins','expected_request'):require(same_json(concrete[key],recipe[key]),'V10 concrete descriptor '+key)
    require(concrete['fresh_build']==recipe['destinations']['build'] and concrete['proposed_outer_log']==recipe['destinations']['log'] and
            concrete['proposed_outer_evidence']==recipe['destinations']['outer_evidence'] and
            concrete['proposed_boundary_outputs']==recipe['destinations']['boundary_outputs'],'V10 exact fresh destinations')
    require(recipe['destinations']['build']=='/workspace/.proof-native/linux-persistent-string-promotion-v5' and
            recipe['destinations']['log']=='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v5.log' and
            recipe['destinations']['outer_evidence']==str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v5') and
            recipe['destinations']['boundary_outputs']==str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v5'),
            'V10 fresh V5 generation paths')
    expected=dict(old['outer_request_expected']);expected.update(build=recipe['destinations']['build'],
            plan=recipe['plan']['path'],source_pins=recipe['pins']['path'])
    require(same_json(request,expected),'V10 exact original request types except three V5 paths')
    raw=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    require(hashlib.sha256(raw).hexdigest()==recipe['expected_request']['sha256'],'V10 literal expected request bytes')
    argv=list(old['command_argv'])
    for flag,path in (('--build',request['build']),('--plan',request['plan']),('--source-pins',request['source_pins'])):
        require(argv.count(flag)==1,'V10 unique fixed producer flag');argv[argv.index(flag)+1]=path
    require(same_json(argv,recipe['command_argv']) and same_json(argv,recovery['command_argv']),'V10 unchanged exact producer argv apart from three paths')
    delta=v10_doc(snapshot,recipe['source_delta']);new_plan=v10_doc(snapshot,recipe['plan']);new_pins=v10_doc(snapshot,recipe['pins'])
    old_plan=v10_doc(snapshot,delta['old_plan']);old_pins=v10_doc(snapshot,delta['old_pins'])
    require(delta['only_changed_module']=='AguaLArenaPoolCopy0Loop' and delta['old_source_sha256']==V10_OLD_SHA and
            delta['new_source_sha256']==V10_NEW_SHA and delta['all_other_source_hashes_and_imports_unchanged']is True and
            same_json(delta['new_plan'],recipe['plan']) and same_json(delta['new_pins'],recipe['pins']) and
            delta['old_plan']['sha256']==old['plan_sha256'] and delta['old_pins']['sha256']==old['source_pins_sha256'],
            'V10 exact one-module source migration')
    expected_plan=json.loads(json.dumps(old_plan,allow_nan=False));expected_plan['modules']['AguaLArenaPoolCopy0Loop']['sha256']=V10_NEW_SHA
    expected_pins=dict(old_pins);expected_pins['AguaLArenaPoolCopy0Loop']=V10_NEW_SHA
    require(old_pins['AguaLArenaPoolCopy0Loop']==V10_OLD_SHA and same_json(new_plan,expected_plan) and
            same_json(new_pins,expected_pins) and len(new_pins)==len(new_plan['modules'])==len(new_plan['order'])==694 and
            sum(len(row['imports'])for row in new_plan['modules'].values())==6675,'V10 all other693 sources/imports unchanged')
    for name,row in new_plan['modules'].items():
        require(row['sha256']==new_pins[name],'V10 dependency/source pin mismatch')
        snapshot.file(ROOT/row['path'],row['sha256'])
    snapshot.file(recipe['producer']['path'],recipe['producer']['sha256'])
    snapshot.file(recipe['baseline_partial_result']['path'],recipe['baseline_partial_result']['sha256'])
    reuse=v10_doc(snapshot,recipe['reuse_derivation'])
    require(reuse['reuse_count']==577 and type(reuse['reuse_count'])is int and reuse['fresh_count']==117 and type(reuse['fresh_count'])is int and
            len(reuse['reuse_in_new_topological_order'])==577 and len(reuse['fresh_compile_in_order'])==117 and
            len(set(reuse['reuse_in_new_topological_order']+reuse['fresh_compile_in_order']))==694 and
            set(reuse['reuse_in_new_topological_order']+reuse['fresh_compile_in_order'])==set(new_plan['order']),
            'V10 complete original577/fresh117 source partition')
    for key in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed','failed_extension_reuse_authorized','proof_acceptance','full_port_complete'):
        require(reuse[key]is False,'V10 source-only reuse is not actual origin acceptance')
    recipe=dict(recipe);recipe['python']=old['python']
    return current,recipe


"""HELD source fragment: pure reader adapters, never production dispatch."""
V11_STATUS = 'HELD'
V11_POOL_SOURCE = '/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0.v'
V11_POOL_BEFORE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'
V11_POOL_OLD = '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
V11_POOL_NEW = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
V11_POOL_FAILED_SOURCE = '/workspace/.proof-native/linux-persistent-string-promotion-v5/AguaLArenaPoolCopy0.v'
V11_POOL_MANIFEST = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v5/archive-manifest.json'
V11_FROZEN_V10 = {'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v10.json','sha256':'a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb'}
V11_V6_RECIPE = {'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launch-candidate-v6.json','sha256':'6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'}
V11_ACTUAL_ANCHORS = {
 'canonical_promotion':None, 'complete_post_disposition_history':None,
 'fresh_one_shot_gate':None, 'fresh_root_absence':None,
 'independent_final_boundary_review':None, 'v5_independent_preservation_review':None,
 'v5_preservation_collections':None, 'v5_root_preservation_disposition':None,
 'v5_whole_generation_manifest':None, 'v6_guard_source_review':None,
 'v6_outer_source_review':None,
}
V11_GENERATION5_ROUTE = {'command_template':None,'source_root_review':None,'source_peer_review':None}

def v11_require_activation():
    require(V11_STATUS == 'REVIEWED_SUCCESSOR' and
            all(value is not None for value in V11_ACTUAL_ANCHORS.values()) and
            all(value is not None for value in V11_GENERATION5_ROUTE.values()),
            'HELD V11 draft: no actual archive, promotion, review, history or dispatch authority')

def v11_pool_provenance(reader, history):
    v11_require_activation()
    return _v11_pool_provenance(reader, history)

def v11_verify_current_recipe(snapshot, recovery, historical, loop_provenance, pool_provenance):
    v11_require_activation()
    return _v11_verify_current_recipe(snapshot, recovery, historical, loop_provenance, pool_provenance)

def _v11_verify_current_recipe(snapshot, recovery, historical, loop_provenance, pool_provenance):
    """Private fictional-check core; the public entry is permanently HELD here."""
    require(recovery['schema']=='persistent_string_promotion_recovery_source_plan_v11' and
            same_json(recovery['current_recipe'],V11_V6_RECIPE) and
            same_json(recovery['recipe'],V11_V6_RECIPE), 'V11 exact V6 recipe selection')
    old_recovery=v10_doc(snapshot,V11_FROZEN_V10)
    # Outer Pool view changes only old Pool reads. The unchanged V10 verifier
    # constructs its own original Loop view for the original V4 predicate.
    prior,old_recipe=v10_verify_current_recipe(
        V11PoolHistoricalSourceView(snapshot,'snapshot',pool_provenance),
        old_recovery,historical,loop_provenance)
    recipe=v10_doc(snapshot,V11_V6_RECIPE)
    require(recipe['schema']=='persistent_string_promotion_v6_recovery_source_plan_v1','V11 V6 schema')
    require(same_json(recipe['actual_anchors'],V11_ACTUAL_ANCHORS),'V11 exact eleven null source anchors')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'actual_job_started','proof_tools_executed','proof_lock_acquired',
                'failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted',
                'current_canonical_matches_candidate_pins','current_process_union_established'):
        require(recipe[key] is False,'V11 inert recipe field '+key)
    require(recipe['status']=='inert_pending_V5_whole_preservation_canonical_promotion_and_fresh_dispatch','V11 inert status')
    require(same_json(recipe['resource_contract'],old_recipe['resource_contract']) and
            same_json(recipe['producer'],old_recipe['producer']) and
            same_json(recipe['baseline_partial_result'],old_recipe['baseline_partial_result']),
            'V11 unchanged producer/original origin/complete resource policy')
    require(type(recipe['expected_reuse']) is int and recipe['expected_reuse']==577 and
            type(recipe['expected_fresh']) is int and recipe['expected_fresh']==117 and
            type(recipe['source_modules']) is int and recipe['source_modules']==694 and
            type(recipe['expected_recursive_kernel_modules']) is int and recipe['expected_recursive_kernel_modules']==694 and
            type(recipe['import_edges']) is int and recipe['import_edges']==6675,'V11 exact closure sizes')
    destinations={'build':'/workspace/.proof-native/linux-persistent-string-promotion-v6',
      'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v6.log',
      'outer_evidence':str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v6'),
      'boundary_outputs':str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v6')}
    require(same_json(recipe['destinations'],destinations),'V11 exact unused V6 destinations')
    concrete=v10_doc(snapshot,recipe['concrete_recipe']);request=v10_doc(snapshot,recipe['expected_request'])
    require(concrete['schema']=='persistent_string_promotion_v6_inert_recipe_v1' and concrete['cwd']==str(ROOT) and
            same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and
            same_json(concrete['resource_contract'],recipe['resource_contract']) and
            same_json(concrete['python_historical_identity'],old_recipe['python']) and
            concrete['shared_proof_lock']=='/workspace/.proof-linux/proof.lock','V11 concrete policy/identity')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created',
                'python_identity_rechecked_now','current_canonical_matches_candidate_pins'):
        require(concrete[key] is False,'V11 inert concrete field '+key)
    for key in ('producer','plan','pins','expected_request','pending_source_substitution'):
        require(same_json(concrete[key],recipe[key]),'V11 concrete descriptor '+key)
    for key,other in (('fresh_build','build'),('proposed_outer_log','log'),('proposed_outer_evidence','outer_evidence'),('proposed_boundary_outputs','boundary_outputs')):
        require(concrete[key]==destinations[other],'V11 concrete destination '+key)
    old_request=v10_doc(snapshot,old_recipe['expected_request'])
    expected=dict(old_request);expected.update(build=destinations['build'],plan=recipe['plan']['path'],source_pins=recipe['pins']['path'])
    require(same_json(request,expected),'V11 request changes only three paths')
    raw=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    require(hashlib.sha256(raw).hexdigest()==recipe['expected_request']['sha256'],'V11 literal request bytes')
    argv=list(old_recipe['command_argv'])
    for flag,path in (('--build',request['build']),('--plan',request['plan']),('--source-pins',request['source_pins'])):
        require(argv.count(flag)==1,'V11 unique producer flag');argv[argv.index(flag)+1]=path
    require(same_json(argv,recipe['command_argv']) and same_json(argv,concrete['producer_argv']) and
            same_json(argv,recovery['command_argv']) and same_json(recipe['resource_contract'],recovery['resource_contract']),
            'V11 exact unchanged producer argv and resource frame')
    delta=v10_doc(snapshot,recipe['source_delta']);new_plan=v10_doc(snapshot,recipe['plan']);new_pins=v10_doc(snapshot,recipe['pins'])
    old_plan=v10_doc(snapshot,old_recipe['plan']);old_pins=v10_doc(snapshot,old_recipe['pins'])
    require(delta['schema']=='persistent_string_promotion_v6_source_delta_v1' and
            delta['only_changed_module']=='AguaLArenaPoolCopy0' and delta['old_source_sha256']==V11_POOL_OLD and
            delta['new_source_sha256']==V11_POOL_NEW and delta['unchanged_Loop_sha256']==V10_NEW_SHA and
            delta['all_other_source_hashes_and_imports_unchanged'] is True,'V11 one exact Pool delta')
    for key,value in (('old_plan',old_recipe['plan']),('old_pins',old_recipe['pins']),('new_plan',recipe['plan']),('new_pins',recipe['pins']),('pending_source_substitution',recipe['pending_source_substitution'])):
        require(same_json(delta[key],value),'V11 chained delta descriptor '+key)
    for key in ('canonical_source_replaced','current_canonical_matches_candidate_pins','proof_acceptance','full_port_complete'):
        require(delta[key] is False,'V11 historical inert delta flag '+key)
    expected_plan=json.loads(json.dumps(old_plan,allow_nan=False));expected_plan['modules']['AguaLArenaPoolCopy0']['sha256']=V11_POOL_NEW
    expected_pins=dict(old_pins);expected_pins['AguaLArenaPoolCopy0']=V11_POOL_NEW
    require(old_pins['AguaLArenaPoolCopy0']==V11_POOL_OLD and old_pins['AguaLArenaPoolCopy0Loop']==V10_NEW_SHA and
            same_json(new_plan,expected_plan) and same_json(new_pins,expected_pins) and
            len(new_pins)==len(new_plan['modules'])==len(new_plan['order'])==694 and
            sum(len(row['imports'])for row in new_plan['modules'].values())==6675,
            'V11 all other693 module rows/order/imports unchanged')
    pending=v10_doc(snapshot,recipe['pending_source_substitution'])
    require(pending['schema']=='persistent_string_promotion_v6_pending_source_substitution_v1' and
            pending['module']=='AguaLArenaPoolCopy0' and pending['canonical_path']==V11_POOL_SOURCE and
            pending['observed_canonical_sha256']==V11_POOL_OLD and pending['candidate_effective_sha256']==V11_POOL_NEW and
            same_json(pending['retained_before_source'],{'path':V11_POOL_BEFORE,'sha256':V11_POOL_OLD}) and
            pending['candidate_source']['path']==V11_POOL_BEFORE.replace('/before/','/after/') and
            pending['candidate_source']['sha256']==V11_POOL_NEW,'V11 exact inert pending source selection')
    for key in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):
        require(pending[key] is False,'V11 pending metadata is not promotion '+key)
    for value in (pending['retained_before_source'],pending['candidate_source'],pending['repair_freeze']):
        value=v10_ref(value);snapshot.file(value['path'],value['sha256'])
    reuse=v10_doc(snapshot,recipe['reuse_derivation']);old_reuse=v10_doc(snapshot,old_recipe['reuse_derivation'])
    for key,count in (('reuse_count',577),('fresh_count',117)):
        require(type(reuse[key]) is int and reuse[key]==count,'V11 exact original partition count')
    for key in ('reuse_in_new_topological_order','fresh_compile_in_order'):
        require(same_json(reuse[key],old_reuse[key]),'V11 exact original ordered partition')
    require(reuse['original_partial583_certificate_sha256']==old_recipe['baseline_partial_result']['sha256'],
            'V11 original partial583 certificate only')
    for key in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed',
                'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','proof_acceptance','full_port_complete'):
        require(reuse[key] is False,'V11 no failed-generation origin acceptance '+key)
    # These are real current canonical requests on the unwrapped reader.
    for name,row in new_plan['modules'].items():
        require(row['sha256']==new_pins[name],'V11 current plan/pins agreement')
        snapshot.file(ROOT/row['path'],row['sha256'])
    for value in (recipe['producer'],recipe['baseline_partial_result']):snapshot.file(value['path'],value['sha256'])
    current=dict(prior)
    current.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],command_argv=recipe['command_argv'],
        expected_request_sha256=recipe['expected_request']['sha256'],build=destinations['build'],outer_log=destinations['log'],outer_evidence=destinations['outer_evidence'])
    recipe=dict(recipe);recipe['python']=old_recipe['python']
    return current,recipe


def _v11_pool_provenance(reader,history):
    """Require retained archive provenance before any old source redirection.

    This is an additional source-membership check. The complete unchanged
    later_history predicate still validates every job, receipt and preservation
    review; this function is never substituted for it.
    """
    require(type(history)is dict and type(history.get('jobs'))is list,'V11 Pool explicit retained job history')
    v10_rejected_fixture(reader,history)
    jobs=[j for j in history['jobs'] if type(j)is dict and type(j.get('session_id'))is int and j['session_id']==73700]
    require(len(jobs)==1,'V11 Pool exact failed V5 session required')
    job=jobs[0]
    require(job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1 and
            job['actual_command_count']==115 and type(job['actual_command_count'])is int and
            type(job['receipt_refs'])is list and len(job['receipt_refs'])==115 and
            job['all_command_receipts_listed']is True,'V11 Pool complete failed V5 command history')
    record=v10_doc(reader,job['preservation'])
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==73700 and
            same_json(record['failed_collection'],job['collection']),'V11 Pool failed generation preservation identity')
    for key in ('whole_generation_preserved','originals_unchanged'):require(record[key]is True,'V11 Pool preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(record[key]is False,'V11 Pool preservation cannot grant origin/proof authority')
    manifest_ref=v10_ref(record['whole_generation_manifest']);require(manifest_ref['path']==V11_POOL_MANIFEST,'V11 Pool fixed whole V5 manifest path')
    manifest=v10_doc(reader,manifest_ref)
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v5' and
            type(manifest['outer_session'])is int and manifest['outer_session']==73700 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V11_POOL_OLD,'V11 Pool archived failed source identity')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V11 Pool archived generation incomplete')
    for key in ('usable_as_origin','kernel_executed','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V11 Pool archived generation widens authority')
    archive=manifest['archive'];require(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and
            type(archive['bytes'])is int and archive['bytes']>0,'V11 Pool whole archive descriptor')
    archive_ref=v10_ref({k:archive[k]for k in ('path','sha256')})
    parent=Path(V11_POOL_MANIFEST).parent
    require(archive_ref['path']==str(parent/'whole-failed-generation.tar.gz'),'V11 Pool whole archive path')
    before_ref={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
    after_ref={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
    before=v10_doc(reader,before_ref);after=v10_doc(reader,after_ref)
    require(same_json(before,after),'V11 Pool whole generation inventory changed')
    for name,path in [('generation/AguaLArenaPoolCopy0.v',V11_POOL_FAILED_SOURCE),
                      ('controls/'+V11_POOL_SOURCE.lstrip('/'),V11_POOL_SOURCE)]:
        row=before.get(name)
        require(type(row)is dict and row.get('path')==path and row.get('kind')=='file' and
                row.get('sha256')==V11_POOL_OLD,'V11 Pool missing exact historical source member')
    require(type(manifest['pins'])is dict and manifest['pins'].get(V11_POOL_SOURCE)==V11_POOL_OLD and
            manifest['pins'].get(V11_POOL_FAILED_SOURCE)==V11_POOL_OLD,'V11 Pool manifest omits historical source pins')
    review=v10_doc(reader,record['independent_review'])
    require(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root' and
            same_json(review['whole_generation_manifest'],manifest_ref) and same_json(review['failed_collection'],job['collection']) and
            same_json(review['blocking_findings'],[]),'V11 Pool independent preservation provenance')
    for key in ('whole_generation_preserved','originals_unchanged'):require(review[key]is True,'V11 Pool independent preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(review[key]is False,'V11 Pool independent preservation scope')
    require(type(review['checked_files'])is dict and all(review['checked_files'].get(v['path'])==v['sha256']
            for v in (manifest_ref,archive_ref,before_ref,after_ref)),'V11 Pool preservation review omits archive/inventory provenance')
    return {'schema':'persistent_string_promotion_v11_pool_historical_source_provenance_v1',
            'manifest':manifest_ref,'archive':archive_ref,
            'before_source':{'path':V11_POOL_BEFORE,'sha256':V11_POOL_OLD}}

class V11PoolHistoricalSourceView:
    """One historical expected-digest substitution, never a physical alias."""
    def __init__(self,reader,mode,provenance):
        require(mode in ('bound','snapshot'),'V11 Pool explicit reader interface')
        require(type(provenance)is dict and set(provenance)=={'schema','manifest','archive','before_source'} and
                provenance['schema']=='persistent_string_promotion_v11_pool_historical_source_provenance_v1' and
                same_json(provenance['before_source'],{'path':V11_POOL_BEFORE,'sha256':V11_POOL_OLD}) and
                v10_ref(provenance['manifest'])['path']==V11_POOL_MANIFEST and
                v10_ref(provenance['archive'])['path']==str(Path(V11_POOL_MANIFEST).parent/'whole-failed-generation.tar.gz'),
                'V11 Pool exact archived historical-source provenance required')
        self.reader=reader;self.mode=mode
        self.file(V11_POOL_BEFORE,V11_POOL_OLD)
        self.file(provenance['archive']['path'],provenance['archive']['sha256'])
    def selected(self,path,digest):
        path=str(path)
        if path==V11_POOL_SOURCE:
            require(digest==V11_POOL_OLD and type(digest)is str,'V11 Pool historical source requires exact old digest')
            return V11_POOL_BEFORE
        require(path!=V11_POOL_BEFORE or digest==V11_POOL_OLD,'V11 Pool retained source digest differs')
        return path
    def file(self,path,digest=None):
        selected=self.selected(path,digest)
        if self.mode=='bound':self.reader.bind(selected,digest,retain=False);return digest
        return self.reader.file(selected,digest)
    def bind(self,path,digest,retain=True,gate=False):
        require(self.mode=='bound' and gate is False,'V11 Pool historical view only supports ordinary bound inputs')
        return self.reader.bind(self.selected(path,digest),digest,retain=retain,gate=False)
    def json(self,path,digest=None):return self.reader.json(self.selected(path,digest),digest)
    def descriptor(self,value):value=v10_ref(value);return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'V11 Pool explicit historical map')
        for path,digest in values.items():self.file(path,digest)
