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
V11_STATUS = 'SOURCE_CANDIDATE'
V11_POOL_SOURCE = '/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0.v'
V11_POOL_BEFORE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'
V11_POOL_OLD = '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'
V11_POOL_NEW = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
V11_POOL_FAILED_SOURCE = '/workspace/.proof-native/linux-persistent-string-promotion-v5/AguaLArenaPoolCopy0.v'
V11_POOL_MANIFEST = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v5/archive-manifest.json'
V11_FROZEN_V10 = {'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v10.json','sha256':'a00b9adec7310d61dc34be81f20cfa4b6b995af12998e7c8253ab596d14f53eb'}
V11_V6_RECIPE = {'path':'/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launch-candidate-v6.json','sha256':'6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'}
V11_INERT_V6_ANCHORS = {
 'canonical_promotion':None, 'complete_post_disposition_history':None,
 'fresh_one_shot_gate':None, 'fresh_root_absence':None,
 'independent_final_boundary_review':None, 'v5_independent_preservation_review':None,
 'v5_preservation_collections':None, 'v5_root_preservation_disposition':None,
 'v5_whole_generation_manifest':None, 'v6_guard_source_review':None,
 'v6_outer_source_review':None,
}
V11_GENERATION5_ROUTE = {'command_template': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json', 'sha256': '543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'}, 'source_root_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-source-review-v1.json', 'sha256': '49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'}, 'source_peer_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-independent-source-review-v1.json', 'sha256': 'd532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'}}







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
    require(same_json(recipe['actual_anchors'],V11_INERT_V6_ANCHORS),'V11 exact eleven null source anchors')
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
    current=v11_current_plan(prior,recovery,recipe)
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


def v11_current_plan(historical,recovery,recipe):
    """Only current source/recipe fields change; predecessor evidence is preserved."""
    require(same_json(recovery['recipe'],recovery['current_recipe']) and
            recipe['schema']=='persistent_string_promotion_v6_recovery_source_plan_v1','V11 fixed V6 recipe')
    answer=dict(historical)
    answer.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],
        command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],
        build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],
        outer_evidence=recipe['destinations']['outer_evidence'])
    require(same_json(answer['resource_contract'],recipe['resource_contract']) and
            answer['driver_sha256']==recipe['producer']['sha256'] and
            answer['partial_certificate_sha256']==recipe['baseline_partial_result']['sha256'] and
            answer['expected_reuse']==recipe['expected_reuse']==577 and
            answer['expected_fresh']==recipe['expected_fresh']==117,'V11 preserved producer/origin/resources')
    return answer

"""Source-only V11 static provenance checks; future runtime authority is not a constant."""
V11_STATIC_BINDING_KEYS = {
    'canonical_promotion', 'v5_root_preservation_disposition',
    'v5_independent_preservation_review', 'v5_whole_generation_manifest',
    'v5_preservation_collection', 'v5_root_actual_review',
    'v5_source_root_review', 'v5_source_peer_review',
}
V11_STATIC_PROVENANCE = {
    'canonical_promotion': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-body-canonical-source-promotion-v1.json',
        'sha256': '4dec58d18663ae9e7f4485ad97a2746c9f43208890b1a7e28147c0b953a88dcf'},
    'v5_root_preservation_disposition': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-failure-preservation-root-disposition-v1.json',
        'sha256': '91fe0ac244407fd4b30335547efe76a3a179f20ec7f95d27897452856f1c6e79'},
    'v5_independent_preservation_review': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-independent-actual-review-v1.json',
        'sha256': '87799efdce0474a05c12cb8cfd93121afd0ae080ea6138ba9aa5a4668418754b'},
    'v5_whole_generation_manifest': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v5/archive-manifest.json',
        'sha256': '33df4970b386f0236ebac7612611694a805dfe5dbc03b9e0c887e5b3bdc2b2f9'},
    'v5_preservation_collection': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation5-preservation-actual-v1/tool-terminal-collection.json',
        'sha256': 'b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c'},
    'v5_root_actual_review': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-actual-review-v1.json',
        'sha256': '18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996'},
    'v5_source_root_review': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-root-source-review-v1.json',
        'sha256': '49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'},
    'v5_source_peer_review': {
        'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation5-preservation-independent-source-review-v1.json',
        'sha256': 'd532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'},
}
V11_POOL_REPAIR_REVIEW = {
    'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-body-reduction-repair-source-v1/root-source-review.json',
    'sha256': '1600534bed806d9cba0f1dfdc2173edaeb6e72040faa4b1b6e9fb0d3f190b331'}
V11_FAILED_COLLECTION = {
    'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json',
    'sha256': 'f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80'}

def v11_require_activation():
    require(V11_STATUS == 'SOURCE_CANDIDATE' and
            set(V11_STATIC_PROVENANCE) == V11_STATIC_BINDING_KEYS and
            all(value is not None for value in V11_STATIC_PROVENANCE.values()),
            'HELD V11 source: exact archive preservation and canonical promotion unresolved')
    for value in V11_STATIC_PROVENANCE.values():
        v10_ref(value)
    require(set(V11_GENERATION5_ROUTE) == {'command_template','source_root_review','source_peer_review'} and
            all(value is not None for value in V11_GENERATION5_ROUTE.values()),
            'HELD V11 source: generation5 exact source route unresolved')
    for value in V11_GENERATION5_ROUTE.values():
        v10_ref(value)
    require(same_json(V11_GENERATION5_ROUTE['source_root_review'],V11_STATIC_PROVENANCE['v5_source_root_review']) and
            same_json(V11_GENERATION5_ROUTE['source_peer_review'],V11_STATIC_PROVENANCE['v5_source_peer_review']),
            'V11 static/source route bindings differ')

def v11_static_provenance(reader):
    """Bind historical preservation and actual canonical promotion, not future gate authority."""
    v11_require_activation()
    values={key:v10_doc(reader,value) for key,value in V11_STATIC_PROVENANCE.items()}
    record=values['v5_root_preservation_disposition']
    require(type(record)is dict and set(record)==set('schema issuer recorded_utc failed_session failed_collection whole_generation_manifest whole_generation_preserved originals_unchanged usable_as_origin preserved_by_sessions independent_review proof_acceptance full_port_complete'.split()),
            'V11 exact root V5 failure preservation disposition')
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==73700 and
            same_json(record['failed_collection'],V11_FAILED_COLLECTION) and
            same_json(record['whole_generation_manifest'],V11_STATIC_PROVENANCE['v5_whole_generation_manifest']) and
            same_json(record['independent_review'],V11_STATIC_PROVENANCE['v5_independent_preservation_review']) and
            same_json(record['preserved_by_sessions'],[64642]),'V11 exact failed/preserving sessions and static disposition anchors')
    for key in ('whole_generation_preserved','originals_unchanged'):
        require(record[key]is True,'V11 preservation incomplete '+key)
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):
        require(record[key]is False,'V11 preservation scope '+key)
    peer=values['v5_independent_preservation_review']
    require(type(peer)is dict and set(peer)==set('schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete'.split()),
            'V11 exact independent preservation review')
    require(peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(peer['reviewer'])is str and peer['reviewer'].strip() and peer['reviewer']!='root' and
            same_json(peer['failed_collection'],V11_FAILED_COLLECTION) and
            same_json(peer['whole_generation_manifest'],record['whole_generation_manifest']) and
            same_json(peer['preservation_collections'],[V11_STATIC_PROVENANCE['v5_preservation_collection']]) and
            same_json(peer['blocking_findings'],[]),'V11 exact independent preserved-generation bindings')
    for key in ('whole_generation_preserved','originals_unchanged'):
        require(peer[key]is True,'V11 independent preservation incomplete '+key)
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):
        require(peer[key]is False,'V11 independent preservation scope '+key)
    manifest=values['v5_whole_generation_manifest']
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v5' and
            type(manifest['outer_session'])is int and manifest['outer_session']==73700 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V11_POOL_OLD,'V11 actual V5 manifest source boundary')
    archive={'path':str(Path(V11_POOL_MANIFEST).parent/'whole-failed-generation.tar.gz'),
             'sha256':'6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c','bytes':44407803}
    require(same_json(manifest['archive'],archive) and manifest['members']==13289 and
            manifest['successful_markers']==689 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==112,
            'V11 exact actual archive and failed progress')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V11 actual manifest preservation incomplete '+key)
    for key in ('kernel_executed','usable_as_origin','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V11 actual manifest scope '+key)
    root=values['v5_root_actual_review']
    require(root['schema']=='promotion_generation5_preservation_root_actual_review_v1' and root['issuer']=='root' and
            type(root['actual_tool_session'])is int and root['actual_tool_session']==64642 and
            root['actual_terminal_chunk']=='4282c6' and type(root['actual_terminal_exit_code'])is int and root['actual_terminal_exit_code']==0 and
            root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['archive_digest_rechecked']is True and
            root['archive_independently_decoded_by_root']is False and same_json(root['archive'],archive) and
            root['archive_manifest_sha256']==V11_STATIC_PROVENANCE['v5_whole_generation_manifest']['sha256'] and
            root['whole_failed_generation_preserved']is True and root['originals_unchanged_during_preservation']is True and
            root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False,
            'V11 exact root actual preservation and honest untimed-poll scope')
    for key in ('current_absence_observed_by_this_review','failed_generation_usable_as_origin','kernel_audit_performed','proof_acceptance','full_port_complete'):
        require(root[key]is False,'V11 root actual preservation scope '+key)
    for value in (V11_FAILED_COLLECTION,V11_STATIC_PROVENANCE['v5_whole_generation_manifest'],
                  V11_STATIC_PROVENANCE['v5_preservation_collection'],{'path':archive['path'],'sha256':archive['sha256']}):
        require(peer['checked_files'].get(value['path'])==value['sha256'],'V11 independent review missing static anchor')
    source=values['v5_source_root_review'];source_peer=values['v5_source_peer_review']
    require(source['schema']=='persistent_string_promotion_generation5_preservation_root_source_review_v1' and source['issuer']=='root' and
            source['source_review_passed']is True and source['actual_preservation_authorized_after_fresh_serial_admission']is True and
            same_json(source['independent_review'],V11_STATIC_PROVENANCE['v5_source_peer_review']) and
            source_peer['schema']=='persistent_string_promotion_generation5_preservation_independent_source_review_v1' and
            source_peer['source_review_passed']is True and same_json(source_peer['blocking_findings'],[]),
            'V11 actual archive source clearances')
    for value in (source,source_peer):
        for key in ('compiler_launch_authorized','proof_acceptance','full_port_complete'):
            require(value[key]is False,'V11 archive source cannot grant compiler authority')
    promotion=values['canonical_promotion']
    expected_keys=set('archive_preservation_commit archive_preservation_commit_pushed canonical_source change_scope compiler_executed_for_repaired_source failed_build_source failed_generation_modified full_port_complete issuer kernel_audit_performed old_source_sha256 proof_acceptance recorded_utc retained_before_source root_actual_preservation root_source_review schema source_repair_applied root_failure_preservation all_694_v6_current_source_pins_match'.split())
    require(type(promotion)is dict and set(promotion)==expected_keys,'V11 exact canonical promotion schema fields')
    require(promotion['schema']=='pool_copy0_body_canonical_source_promotion_v1' and promotion['issuer']=='root' and
            promotion['source_repair_applied']is True and promotion['all_694_v6_current_source_pins_match']is True and
            promotion['archive_preservation_commit_pushed']is True and type(promotion['archive_preservation_commit'])is str and
            re.fullmatch('[0-9a-f]{40}',promotion['archive_preservation_commit'])is not None and
            type(promotion['change_scope'])is str and bool(promotion['change_scope'].strip()) and
            promotion['old_source_sha256']==V11_POOL_OLD,'V11 actual proof-body canonical promotion')
    for key,value in (
        ('canonical_source',{'path':V11_POOL_SOURCE,'sha256':V11_POOL_NEW}),
        ('retained_before_source',{'path':V11_POOL_BEFORE,'sha256':V11_POOL_OLD}),
        ('failed_build_source',{'path':V11_POOL_FAILED_SOURCE,'sha256':V11_POOL_OLD}),
        ('root_actual_preservation',V11_STATIC_PROVENANCE['v5_root_actual_review']),
        ('root_failure_preservation',V11_STATIC_PROVENANCE['v5_root_preservation_disposition']),
        ('root_source_review',V11_POOL_REPAIR_REVIEW)):
        require(same_json(promotion[key],value),'V11 canonical promotion anchor '+key)
    for key in ('compiler_executed_for_repaired_source','failed_generation_modified','kernel_audit_performed','proof_acceptance','full_port_complete'):
        require(promotion[key]is False,'V11 source promotion widens acceptance '+key)
    # Actual source checks use the unwrapped reader, never a historical alias.
    for value in (promotion['canonical_source'],promotion['retained_before_source'],promotion['failed_build_source'],promotion['root_source_review']):
        if hasattr(reader,'file'):
            reader.file(value['path'],value['sha256'])
        else:
            reader.bind(value['path'],value['sha256'],retain=False)
    return values

def v11_pool_provenance(reader,history):
    v11_static_provenance(reader)
    result=_v11_pool_provenance(reader,history)
    require(same_json(result['manifest'],V11_STATIC_PROVENANCE['v5_whole_generation_manifest']),
            'V11 dynamic history differs from static V5 preservation')
    return result

def v11_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance):
    v11_static_provenance(snapshot)
    require(same_json(pool_provenance['manifest'],V11_STATIC_PROVENANCE['v5_whole_generation_manifest']),
            'V11 current recipe requires bound V5 provenance')
    return _v11_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance)



"""Additive V12: exact archived5167 view and physical current809b recipe."""
V12_STATUS = 'SOURCE_CANDIDATE'
V12_POOL_SOURCE = '/workspace/conleche-to-hol-rocq/rocq/AguaLArenaPoolCopy0.v'
V12_POOL_BEFORE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-v6-qed-factor-source-v1/before.v'
V12_POOL_CANDIDATE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/pool-copy0-v6-qed-factor-source-v1/AguaLArenaPoolCopy0.v'
V12_POOL_OLD = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
V12_POOL_NEW = '809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
V12_POOL_FAILED_SOURCE = '/workspace/.proof-native/linux-persistent-string-promotion-v6/AguaLArenaPoolCopy0.v'
V12_POOL_MANIFEST = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v6/archive-manifest.json'
V12_FROZEN_V11 = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v11.json', 'sha256': '5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e'}
V12_V7_RECIPE = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launch-candidate-v7.json', 'sha256': '183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2'}
V12_INERT_V7_ANCHORS = {'canonical_promotion': None, 'complete_post_disposition_history': None, 'fresh_one_shot_gate': None, 'fresh_root_absence': None, 'independent_final_boundary_review': None, 'v6_independent_preservation_review': None, 'v6_preservation_collections': None, 'v6_root_preservation_disposition': None, 'v6_whole_generation_manifest': None, 'v7_guard_source_review': None, 'v7_outer_source_review': None}
V12_STATIC_PROVENANCE = {'canonical_promotion': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json', 'sha256': '184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79'}, 'v6_root_preservation_disposition': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json', 'sha256': '03328d58931aa11aad7a1477426df833215faf304b636b71bf4098808de8fa1c'}, 'v6_independent_preservation_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json', 'sha256': 'd7c29b653d67285e6e2a54a31b660f00629198b5d4b063b44f265eb0fdeb85d2'}, 'v6_whole_generation_manifest': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v6/archive-manifest.json', 'sha256': '1647641bc519f4be7a0544749c975fff4cd7256b3ab09944b18cc924c9dcb5e2'}, 'v6_preservation_collection': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation6-preservation-actual-v1/tool-terminal-collection.json', 'sha256': '5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd'}, 'v6_root_actual_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation6-preservation-root-actual-review-v1.json', 'sha256': '563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c'}, 'v6_source_root_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation6-preservation-root-source-review-v1.json', 'sha256': '2fdd390351b860e35b6fcb18d60b4d067cec0199f0689e95ac4ebf684d12c813'}, 'v6_source_peer_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation6-preservation-independent-source-review-v1.json', 'sha256': '6a533671b624a4287781e84ec79969e2cca897282e38d5131a78b8bf7af30a8d'}}
V12_FAILED_COLLECTION = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json', 'sha256': 'e4be7f068e6f13bebb742edfb900c18d36864eeca0fbd31e780c1d93cde9c3ab'}
V12_CANDIDATE_SOURCE_REVIEW = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-v6-qed-factor-independent-source-review-v1.json', 'sha256': '72444137afe0918a8494a447b86617465fb61d616fc31ab9c644581241a2e006'}
V12_CANDIDATE_ROOT_ACTUAL = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-v6-qed-factor-root-actual-review-v1.json', 'sha256': '5054e57b7d5f890694327a2a89c922dbcf8df4189f5d3f6123c666e93a852b2c'}
V12_CANDIDATE_PEER_ACTUAL = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/pool-copy0-v6-qed-factor-independent-actual-review-v1.json', 'sha256': 'b4823568dc038677f0fb303ced9558955bcb86c1ce8b798e6684093f24d6a114'}
V12_V7_PLAN = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-linux-dependencies-v7.json', 'sha256': '1931ac4152624fb3b60c6081b2a22a96550c516c8f1d1031bfce7ff2fb4588bd'}
V12_V7_PINS = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-linux-source-pins-v7.json', 'sha256': 'fef512b242b9237cd8b8f9dc079d0df294677ba1ac0a4a63c19b55190d24ea1c'}
V12_V7_SOURCE_PEER = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-launch-source-v7/independent-review/review.json', 'sha256': 'c446fff70e7b4be74cf45a1a40e5e9f4a2d713be06075801caefbe5c42ecaa41'}
V12_PROMOTION_FIELDS = ['all_694_v7_current_source_pins_match', 'candidate_source', 'canonical_promotion_executed', 'canonical_source', 'checked_files', 'compiler_launch_authorized', 'current_absence_observed', 'diagnostic_objects_reusable', 'failed_build_source', 'full_port_complete', 'imports_and_statements_and_second_proof_unchanged', 'independent_actual_candidate_review', 'independent_source_candidate_review', 'issuer', 'only_first_proof_body_changed', 'physically_checked_current_source_bytes', 'physically_checked_current_source_count', 'promotion_ready_recipe', 'proof_acceptance', 'recorded_utc', 'recursive_kernel_audit_performed', 'retained_and_failed_sources_unchanged', 'retained_before_source', 'root_actual_candidate_review', 'root_actual_preservation', 'root_failure_preservation', 'schema', 'shared_lock_held_during_promotion_and_rehash', 'usable_as_origin', 'v7_independent_source_review', 'v7_pins', 'v7_plan', 'whole694_endpoint_accepted']

def _v12_verify_current_recipe(snapshot, recovery, historical, loop_provenance, pool_provenance, new_pool_provenance):
    """Exact successor core; public entry first validates completed static provenance."""
    require(recovery['schema']=='persistent_string_promotion_recovery_source_plan_v12' and
            same_json(recovery['current_recipe'],V12_V7_RECIPE) and
            same_json(recovery['recipe'],V12_V7_RECIPE), 'V12 exact V7 recipe selection')
    old_recovery=v10_doc(snapshot,V12_FROZEN_V11)
    # Outer5167 view changes only historical V6 Pool reads. The unchanged
    # V11 verifier retains its own31b and original Loop historical selectors.
    prior,old_recipe=v11_verify_current_recipe(
        V12PoolHistoricalSourceView(snapshot,'snapshot',new_pool_provenance),
        old_recovery,historical,loop_provenance,pool_provenance)
    recipe=v10_doc(snapshot,V12_V7_RECIPE)
    require(recipe['schema']=='persistent_string_promotion_v7_recovery_source_plan_v1','V12 V7 schema')
    require(same_json(recipe['actual_anchors'],V12_INERT_V7_ANCHORS),'V12 exact eleven null source anchors')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'actual_job_started','proof_tools_executed','proof_lock_acquired',
                'failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted',
                'current_canonical_matches_candidate_pins','current_process_union_established'):
        require(recipe[key] is False,'V12 inert recipe field '+key)
    require(recipe['status']=='inert_pending_V6_preservation_canonical_promotion_and_fresh_dispatch','V12 inert status')
    require(same_json(recipe['resource_contract'],old_recipe['resource_contract']) and
            same_json(recipe['producer'],old_recipe['producer']) and
            same_json(recipe['baseline_partial_result'],old_recipe['baseline_partial_result']),
            'V12 unchanged producer/original origin/complete resource policy')
    require(type(recipe['expected_reuse']) is int and recipe['expected_reuse']==577 and
            type(recipe['expected_fresh']) is int and recipe['expected_fresh']==117 and
            type(recipe['source_modules']) is int and recipe['source_modules']==694 and
            type(recipe['expected_recursive_kernel_modules']) is int and recipe['expected_recursive_kernel_modules']==694 and
            type(recipe['import_edges']) is int and recipe['import_edges']==6675,'V12 exact closure sizes')
    destinations={'build':'/workspace/.proof-native/linux-persistent-string-promotion-v7',
      'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v7.log',
      'outer_evidence':str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v7'),
      'boundary_outputs':str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v7')}
    require(same_json(recipe['destinations'],destinations),'V12 exact unused V7 destinations')
    concrete=v10_doc(snapshot,recipe['concrete_recipe']);request=v10_doc(snapshot,recipe['expected_request'])
    require(concrete['schema']=='persistent_string_promotion_v7_inert_recipe_v1' and concrete['cwd']==str(ROOT) and
            same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and
            same_json(concrete['resource_contract'],recipe['resource_contract']) and
            same_json(concrete['python_historical_identity'],old_recipe['python']) and
            concrete['shared_proof_lock']=='/workspace/.proof-linux/proof.lock','V12 concrete policy/identity')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created',
                'python_identity_rechecked_now','current_canonical_matches_candidate_pins'):
        require(concrete[key] is False,'V12 inert concrete field '+key)
    for key in ('producer','plan','pins','expected_request','pending_source_substitution'):
        require(same_json(concrete[key],recipe[key]),'V12 concrete descriptor '+key)
    for key,other in (('fresh_build','build'),('proposed_outer_log','log'),('proposed_outer_evidence','outer_evidence'),('proposed_boundary_outputs','boundary_outputs')):
        require(concrete[key]==destinations[other],'V12 concrete destination '+key)
    old_request=v10_doc(snapshot,old_recipe['expected_request'])
    expected=dict(old_request);expected.update(build=destinations['build'],plan=recipe['plan']['path'],source_pins=recipe['pins']['path'])
    require(same_json(request,expected),'V12 request changes only three paths')
    raw=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    require(hashlib.sha256(raw).hexdigest()==recipe['expected_request']['sha256'],'V12 literal request bytes')
    argv=list(old_recipe['command_argv'])
    for flag,path in (('--build',request['build']),('--plan',request['plan']),('--source-pins',request['source_pins'])):
        require(argv.count(flag)==1,'V12 unique producer flag');argv[argv.index(flag)+1]=path
    require(same_json(argv,recipe['command_argv']) and same_json(argv,concrete['producer_argv']) and
            same_json(argv,recovery['command_argv']) and same_json(recipe['resource_contract'],recovery['resource_contract']),
            'V12 exact unchanged producer argv and resource frame')
    delta=v10_doc(snapshot,recipe['source_delta']);new_plan=v10_doc(snapshot,recipe['plan']);new_pins=v10_doc(snapshot,recipe['pins'])
    old_plan=v10_doc(snapshot,old_recipe['plan']);old_pins=v10_doc(snapshot,old_recipe['pins'])
    require(delta['schema']=='persistent_string_promotion_v7_source_delta_v1' and
            delta['only_changed_module']=='AguaLArenaPoolCopy0' and delta['old_source_sha256']==V12_POOL_OLD and
            delta['new_source_sha256']==V12_POOL_NEW and delta['unchanged_Loop_sha256']==V10_NEW_SHA and
            delta['all_other_source_hashes_and_imports_unchanged'] is True,'V12 one exact Pool delta')
    for key,value in (('old_plan',old_recipe['plan']),('old_pins',old_recipe['pins']),('new_plan',recipe['plan']),('new_pins',recipe['pins']),('pending_source_substitution',recipe['pending_source_substitution'])):
        require(same_json(delta[key],value),'V12 chained delta descriptor '+key)
    for key in ('canonical_source_replaced','current_canonical_matches_candidate_pins','proof_acceptance','full_port_complete'):
        require(delta[key] is False,'V12 historical inert delta flag '+key)
    expected_plan=json.loads(json.dumps(old_plan,allow_nan=False));expected_plan['modules']['AguaLArenaPoolCopy0']['sha256']=V12_POOL_NEW
    expected_pins=dict(old_pins);expected_pins['AguaLArenaPoolCopy0']=V12_POOL_NEW
    require(old_pins['AguaLArenaPoolCopy0']==V12_POOL_OLD and old_pins['AguaLArenaPoolCopy0Loop']==V10_NEW_SHA and
            same_json(new_plan,expected_plan) and same_json(new_pins,expected_pins) and
            len(new_pins)==len(new_plan['modules'])==len(new_plan['order'])==694 and
            sum(len(row['imports'])for row in new_plan['modules'].values())==6675,
            'V12 all other693 module rows/order/imports unchanged')
    pending=v10_doc(snapshot,recipe['pending_source_substitution'])
    require(pending['schema']=='persistent_string_promotion_v7_pending_source_substitution_v1' and
            pending['module']=='AguaLArenaPoolCopy0' and pending['canonical_path']==V12_POOL_SOURCE and
            pending['observed_canonical_sha256']==V12_POOL_OLD and pending['candidate_effective_sha256']==V12_POOL_NEW and
            same_json(pending['retained_before_source'],{'path':V12_POOL_BEFORE,'sha256':V12_POOL_OLD}) and
            pending['candidate_source']['path']==V12_POOL_CANDIDATE and
            pending['candidate_source']['sha256']==V12_POOL_NEW,'V12 exact inert pending source selection')
    for key in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):
        require(pending[key] is False,'V12 pending metadata is not promotion '+key)
    for value in (pending['retained_before_source'],pending['candidate_source'],pending['repair_freeze']):
        value=v10_ref(value);snapshot.file(value['path'],value['sha256'])
    reuse=v10_doc(snapshot,recipe['reuse_derivation']);old_reuse=v10_doc(snapshot,old_recipe['reuse_derivation'])
    for key,count in (('reuse_count',577),('fresh_count',117)):
        require(type(reuse[key]) is int and reuse[key]==count,'V12 exact original partition count')
    for key in ('reuse_in_new_topological_order','fresh_compile_in_order'):
        require(same_json(reuse[key],old_reuse[key]),'V12 exact original ordered partition')
    require(reuse['original_partial583_certificate_sha256']==old_recipe['baseline_partial_result']['sha256'],
            'V12 original partial583 certificate only')
    for key in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed',
                'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','failed_v6_artifacts_reusable','proof_acceptance','full_port_complete'):
        require(reuse[key] is False,'V12 no failed-generation origin acceptance '+key)
    # These are real current canonical requests on the unwrapped reader.
    for name,row in new_plan['modules'].items():
        require(row['sha256']==new_pins[name],'V12 current plan/pins agreement')
        snapshot.file(ROOT/row['path'],row['sha256'])
    for value in (recipe['producer'],recipe['baseline_partial_result']):snapshot.file(value['path'],value['sha256'])
    current=v12_current_plan(prior,recovery,recipe)
    recipe=dict(recipe);recipe['python']=old_recipe['python']
    return current,recipe

def _v12_pool_provenance(reader,history):
    """Require retained archive provenance before any old source redirection.

    This is an additional source-membership check. The complete unchanged
    later_history predicate still validates every job, receipt and preservation
    review; this function is never substituted for it.
    """
    require(type(history)is dict and type(history.get('jobs'))is list,'V12 Pool explicit retained job history')
    v10_rejected_fixture(reader,history)
    jobs=[j for j in history['jobs'] if type(j)is dict and type(j.get('session_id'))is int and j['session_id']==70628]
    require(len(jobs)==1,'V12 Pool exact failed V6 session required')
    job=jobs[0]
    require(job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1 and
            job['actual_command_count']==115 and type(job['actual_command_count'])is int and
            type(job['receipt_refs'])is list and len(job['receipt_refs'])==115 and
            job['all_command_receipts_listed']is True,'V12 Pool complete failed V6 command history')
    record=v10_doc(reader,job['preservation'])
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==70628 and
            same_json(record['failed_collection'],job['collection']),'V12 Pool failed generation preservation identity')
    for key in ('whole_generation_preserved','originals_unchanged'):require(record[key]is True,'V12 Pool preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(record[key]is False,'V12 Pool preservation cannot grant origin/proof authority')
    manifest_ref=v10_ref(record['whole_generation_manifest']);require(manifest_ref['path']==V12_POOL_MANIFEST,'V12 Pool fixed whole V6 manifest path')
    manifest=v10_doc(reader,manifest_ref)
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v6' and
            type(manifest['outer_session'])is int and manifest['outer_session']==70628 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V12_POOL_OLD,'V12 Pool archived failed source identity')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V12 Pool archived generation incomplete')
    for key in ('usable_as_origin','kernel_executed','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V12 Pool archived generation widens authority')
    archive=manifest['archive'];require(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and
            type(archive['bytes'])is int and archive['bytes']>0,'V12 Pool whole archive descriptor')
    archive_ref=v10_ref({k:archive[k]for k in ('path','sha256')})
    parent=Path(V12_POOL_MANIFEST).parent
    require(archive_ref['path']==str(parent/'whole-failed-generation.tar.gz'),'V12 Pool whole archive path')
    before_ref={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
    after_ref={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
    before=v10_doc(reader,before_ref);after=v10_doc(reader,after_ref)
    require(same_json(before,after),'V12 Pool whole generation inventory changed')
    for name,path in [('generation/AguaLArenaPoolCopy0.v',V12_POOL_FAILED_SOURCE),
                      ('controls/'+V12_POOL_SOURCE.lstrip('/'),V12_POOL_SOURCE)]:
        row=before.get(name)
        require(type(row)is dict and row.get('path')==path and row.get('kind')=='file' and
                row.get('sha256')==V12_POOL_OLD,'V12 Pool missing exact historical source member')
    require(type(manifest['pins'])is dict and manifest['pins'].get(V12_POOL_SOURCE)==V12_POOL_OLD and
            manifest['pins'].get(V12_POOL_FAILED_SOURCE)==V12_POOL_OLD,'V12 Pool manifest omits historical source pins')
    review=v10_doc(reader,record['independent_review'])
    require(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root' and
            same_json(review['whole_generation_manifest'],manifest_ref) and same_json(review['failed_collection'],job['collection']) and
            same_json(review['blocking_findings'],[]),'V12 Pool independent preservation provenance')
    for key in ('whole_generation_preserved','originals_unchanged'):require(review[key]is True,'V12 Pool independent preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(review[key]is False,'V12 Pool independent preservation scope')
    require(type(review['checked_files'])is dict and all(review['checked_files'].get(v['path'])==v['sha256']
            for v in (manifest_ref,archive_ref,before_ref,after_ref)),'V12 Pool preservation review omits archive/inventory provenance')
    return {'schema':'persistent_string_promotion_v12_pool_historical_source_provenance_v1',
            'manifest':manifest_ref,'archive':archive_ref,
            'before_source':{'path':V12_POOL_BEFORE,'sha256':V12_POOL_OLD}}

class V12PoolHistoricalSourceView:
    """One historical expected-digest substitution, never a physical alias."""
    def __init__(self,reader,mode,provenance):
        require(mode in ('bound','snapshot'),'V12 Pool explicit reader interface')
        require(type(provenance)is dict and set(provenance)=={'schema','manifest','archive','before_source'} and
                provenance['schema']=='persistent_string_promotion_v12_pool_historical_source_provenance_v1' and
                same_json(provenance['before_source'],{'path':V12_POOL_BEFORE,'sha256':V12_POOL_OLD}) and
                v10_ref(provenance['manifest'])['path']==V12_POOL_MANIFEST and
                v10_ref(provenance['archive'])['path']==str(Path(V12_POOL_MANIFEST).parent/'whole-failed-generation.tar.gz'),
                'V12 Pool exact archived historical-source provenance required')
        self.reader=reader;self.mode=mode
        self.file(V12_POOL_BEFORE,V12_POOL_OLD)
        self.file(provenance['archive']['path'],provenance['archive']['sha256'])
    def selected(self,path,digest):
        path=str(path)
        if path==V12_POOL_SOURCE:
            require(digest==V12_POOL_OLD and type(digest)is str,'V12 Pool historical source requires exact old digest')
            return V12_POOL_BEFORE
        require(path!=V12_POOL_BEFORE or digest==V12_POOL_OLD,'V12 Pool retained source digest differs')
        return path
    def file(self,path,digest=None):
        selected=self.selected(path,digest)
        if self.mode=='bound':self.reader.bind(selected,digest,retain=False);return digest
        return self.reader.file(selected,digest)
    def bind(self,path,digest,retain=True,gate=False):
        require(self.mode=='bound' and gate is False,'V12 Pool historical view only supports ordinary bound inputs')
        return self.reader.bind(self.selected(path,digest),digest,retain=retain,gate=False)
    def json(self,path,digest=None):return self.reader.json(self.selected(path,digest),digest)
    def descriptor(self,value):value=v10_ref(value);return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'V12 Pool explicit historical map')
        for path,digest in values.items():self.file(path,digest)

def v12_current_plan(historical,recovery,recipe):
    """Only current source/recipe fields change; predecessor evidence is preserved."""
    require(same_json(recovery['recipe'],recovery['current_recipe']) and
            recipe['schema']=='persistent_string_promotion_v7_recovery_source_plan_v1','V12 fixed V7 recipe')
    answer=dict(historical)
    answer.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],
        command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],
        build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],
        outer_evidence=recipe['destinations']['outer_evidence'])
    require(same_json(answer['resource_contract'],recipe['resource_contract']) and
            answer['driver_sha256']==recipe['producer']['sha256'] and
            answer['partial_certificate_sha256']==recipe['baseline_partial_result']['sha256'] and
            answer['expected_reuse']==recipe['expected_reuse']==577 and
            answer['expected_fresh']==recipe['expected_fresh']==117,'V12 preserved producer/origin/resources')
    return answer

def v12_require_activation():
    require(V12_STATUS=='SOURCE_CANDIDATE' and
            set(V12_STATIC_PROVENANCE)=={'canonical_promotion','v6_root_preservation_disposition',
             'v6_independent_preservation_review','v6_whole_generation_manifest','v6_preservation_collection',
             'v6_root_actual_review','v6_source_root_review','v6_source_peer_review'} and
            all(value is not None for value in V12_STATIC_PROVENANCE.values()),
            'HELD V12 source: completed static preservation/promotion bindings unresolved')
    for value in V12_STATIC_PROVENANCE.values():v10_ref(value)

def v12_pool_provenance(reader,history):
    v12_static_provenance(reader)
    result=_v12_pool_provenance(reader,history)
    require(same_json(result['manifest'],V12_STATIC_PROVENANCE['v6_whole_generation_manifest']),
            'V12 dynamic history differs from static V6 preservation')
    return result

def v12_prior_pool_provenance(reader,history):
    provenance=v12_pool_provenance(reader,history)
    mode='snapshot' if hasattr(reader,'file') else 'bound'
    return v11_pool_provenance(V12PoolHistoricalSourceView(reader,mode,provenance),history)

def v12_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance):
    v12_static_provenance(snapshot)
    require(same_json(new_pool_provenance['manifest'],V12_STATIC_PROVENANCE['v6_whole_generation_manifest']),
            'V12 current recipe requires bound V6 provenance')
    return _v12_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance)


def v12_static_provenance(reader):
    """Bind historical preservation and actual canonical promotion, not future gate authority."""
    v12_require_activation()
    values={key:v10_doc(reader,value) for key,value in V12_STATIC_PROVENANCE.items()}
    record=values['v6_root_preservation_disposition']
    require(type(record)is dict and set(record)==set('schema issuer recorded_utc failed_session failed_collection whole_generation_manifest whole_generation_preserved originals_unchanged usable_as_origin preserved_by_sessions independent_review proof_acceptance full_port_complete'.split()),
            'V12 exact root V6 failure preservation disposition')
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==70628 and
            same_json(record['failed_collection'],V12_FAILED_COLLECTION) and
            same_json(record['whole_generation_manifest'],V12_STATIC_PROVENANCE['v6_whole_generation_manifest']) and
            same_json(record['independent_review'],V12_STATIC_PROVENANCE['v6_independent_preservation_review']) and
            same_json(record['preserved_by_sessions'],[20696]),'V12 exact failed/preserving sessions and static disposition anchors')
    for key in ('whole_generation_preserved','originals_unchanged'):
        require(record[key]is True,'V12 preservation incomplete '+key)
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):
        require(record[key]is False,'V12 preservation scope '+key)
    peer=values['v6_independent_preservation_review']
    require(type(peer)is dict and set(peer)==set('schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete'.split()),
            'V12 exact independent preservation review')
    require(peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(peer['reviewer'])is str and peer['reviewer'].strip() and peer['reviewer']!='root' and
            same_json(peer['failed_collection'],V12_FAILED_COLLECTION) and
            same_json(peer['whole_generation_manifest'],record['whole_generation_manifest']) and
            same_json(peer['preservation_collections'],[V12_STATIC_PROVENANCE['v6_preservation_collection']]) and
            same_json(peer['blocking_findings'],[]),'V12 exact independent preserved-generation bindings')
    for key in ('whole_generation_preserved','originals_unchanged'):
        require(peer[key]is True,'V12 independent preservation incomplete '+key)
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):
        require(peer[key]is False,'V12 independent preservation scope '+key)
    manifest=values['v6_whole_generation_manifest']
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v6' and
            type(manifest['outer_session'])is int and manifest['outer_session']==70628 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V12_POOL_OLD,'V12 actual V6 manifest source boundary')
    archive={'path':str(Path(V12_POOL_MANIFEST).parent/'whole-failed-generation.tar.gz'),
             'sha256':'4ff6cd1dfdd2616712baccdf905d72029bbcadb97155f1ec2265d909668feb19','bytes':47944859}
    require(same_json(manifest['archive'],archive) and manifest['members']==13343 and
            manifest['successful_markers']==689 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==112,
            'V12 exact actual archive and failed progress')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V12 actual manifest preservation incomplete '+key)
    for key in ('kernel_executed','usable_as_origin','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V12 actual manifest scope '+key)
    root=values['v6_root_actual_review']
    require(root['schema']=='promotion_generation6_preservation_root_actual_review_v1' and root['issuer']=='root' and
            type(root['actual_tool_session'])is int and root['actual_tool_session']==20696 and
            root['actual_terminal_chunk']=='27611d' and type(root['actual_terminal_exit_code'])is int and root['actual_terminal_exit_code']==0 and
            root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['archive_digest_rechecked']is True and
            root['archive_independently_decoded_by_root']is False and same_json(root['archive'],archive) and
            root['archive_manifest_sha256']==V12_STATIC_PROVENANCE['v6_whole_generation_manifest']['sha256'] and
            root['whole_failed_generation_preserved']is True and root['originals_unchanged_during_preservation']is True and
            root['per_poll_local_recorded_utc_available']is True and root['per_poll_clock_chronology_claimed']is True,
            'V12 exact root actual preservation and honest strict timed-poll scope')
    for key in ('current_absence_observed_by_this_review','failed_generation_usable_as_origin','kernel_audit_performed','proof_acceptance','full_port_complete'):
        require(root[key]is False,'V12 root actual preservation scope '+key)
    for value in (V12_FAILED_COLLECTION,V12_STATIC_PROVENANCE['v6_whole_generation_manifest'],
                  V12_STATIC_PROVENANCE['v6_preservation_collection'],{'path':archive['path'],'sha256':archive['sha256']}):
        require(peer['checked_files'].get(value['path'])==value['sha256'],'V12 independent review missing static anchor')
    source=values['v6_source_root_review'];source_peer=values['v6_source_peer_review']
    require(source['schema']=='persistent_string_promotion_generation6_preservation_root_source_review_v1' and source['issuer']=='root' and
            source['source_review_passed']is True and source['actual_preservation_authorized_after_fresh_serial_admission']is True and
            same_json(source['independent_review'],V12_STATIC_PROVENANCE['v6_source_peer_review']) and
            source_peer['schema']=='persistent_string_promotion_generation6_preservation_independent_source_review_v1' and
            source_peer['source_review_passed']is True and same_json(source_peer['blocking_findings'],[]),
            'V12 actual archive source clearances')
    require(source['compiler_launch_authorized']is False and source_peer['execution_authorization']is False,
            'V12 exact root/peer archive-source authority fields')
    for value in (source,source_peer):
        for key in ('proof_acceptance','full_port_complete'):
            require(value[key]is False,'V12 archive source cannot grant proof authority')
    promotion=values['canonical_promotion']
    require(type(promotion)is dict and V12_PROMOTION_FIELDS is not None and
            sorted(promotion)==V12_PROMOTION_FIELDS,'V12 exact frozen canonical promotion fields')
    require(promotion['schema']=='pool_copy0_v6_qed_factor_canonical_source_promotion_v1' and
            promotion['issuer']=='root' and promotion['all_694_v7_current_source_pins_match']is True,
            'V12 actual root canonical source promotion and full current694 source check')
    for key in ('canonical_promotion_executed','retained_and_failed_sources_unchanged',
                'imports_and_statements_and_second_proof_unchanged','only_first_proof_body_changed',
                'shared_lock_held_during_promotion_and_rehash'):
        require(promotion[key]is True,'V12 completed source-only promotion '+key)
    require(type(promotion['physically_checked_current_source_count'])is int and promotion['physically_checked_current_source_count']==694 and
            type(promotion['physically_checked_current_source_bytes'])is int and promotion['physically_checked_current_source_bytes']==3010306,
            'V12 exact root source-only physical census')
    for key,value in (
        ('canonical_source',{'path':V12_POOL_SOURCE,'sha256':V12_POOL_NEW}),
        ('retained_before_source',{'path':V12_POOL_BEFORE,'sha256':V12_POOL_OLD}),
        ('failed_build_source',{'path':V12_POOL_FAILED_SOURCE,'sha256':V12_POOL_OLD}),
        ('candidate_source',{'path':V12_POOL_CANDIDATE,'sha256':V12_POOL_NEW}),
        ('root_actual_preservation',V12_STATIC_PROVENANCE['v6_root_actual_review']),
        ('root_failure_preservation',V12_STATIC_PROVENANCE['v6_root_preservation_disposition']),
        ('root_actual_candidate_review',V12_CANDIDATE_ROOT_ACTUAL),
        ('independent_actual_candidate_review',V12_CANDIDATE_PEER_ACTUAL),
        ('independent_source_candidate_review',V12_CANDIDATE_SOURCE_REVIEW),
        ('v7_plan',V12_V7_PLAN),('v7_pins',V12_V7_PINS),('v7_independent_source_review',V12_V7_SOURCE_PEER)):
        require(same_json(promotion[key],value),'V12 canonical promotion anchor '+key)
    for key in ('compiler_launch_authorized','current_absence_observed','recursive_kernel_audit_performed',
                'whole694_endpoint_accepted','diagnostic_objects_reusable','proof_acceptance','full_port_complete','usable_as_origin'):
        require(promotion[key]is False,'V12 source promotion cannot accept a proof origin '+key)
    plan=v10_doc(reader,V12_V7_PLAN);pins=v10_doc(reader,V12_V7_PINS)
    require(type(promotion['checked_files'])is dict and len(plan['modules'])==len(pins)==694 and
            all(row['sha256']==pins[name] and promotion['checked_files'].get(str(ROOT/row['path']))==row['sha256']
                for name,row in plan['modules'].items()),'V12 root promotion binds every current694 source declaration')
    root_candidate=v10_doc(reader,V12_CANDIDATE_ROOT_ACTUAL)
    peer_candidate=v10_doc(reader,V12_CANDIDATE_PEER_ACTUAL)
    require(root_candidate['schema']=='pool_copy0_v6_qed_factor_root_actual_review_v1' and root_candidate['issuer']=='root' and
            peer_candidate['schema']=='pool_copy0_v6_qed_factor_independent_actual_review_v1' and
            peer_candidate['issuer']=='independent' and peer_candidate['diagnostic_review_passed']is True and
            same_json(peer_candidate['blocking_findings'],[]) and
            same_json(peer_candidate['root_actual_review'],V12_CANDIDATE_ROOT_ACTUAL) and
            same_json(peer_candidate['source_review'],V12_CANDIDATE_SOURCE_REVIEW) and
            same_json(peer_candidate['candidate'],{'path':V12_POOL_CANDIDATE,'sha256':V12_POOL_NEW}),
            'V12 independently reviewed isolated candidate only')
    for candidate in (root_candidate,peer_candidate):
        require(type(candidate['actual_tool_session'])is int and candidate['actual_tool_session']==46293 and
                type(candidate['actual_terminal_exit_code'])is int and candidate['actual_terminal_exit_code']==0 and
                type(candidate['compiler_exit_code'])is int and candidate['compiler_exit_code']==0 and
                candidate['status']=='command_passed_not_proof_accepted','V12 exact isolated candidate terminal')
        for key in ('all588_inputs_unchanged','full_actual_start_polls_terminal_verified',
                    'both_original_exports_report_closed_under_global_context','both_qed_checks_reported_completed','diagnostic_only'):
            require(candidate[key]is True,'V12 isolated candidate review incomplete '+key)
        for key in ('current_absence_observed','recursive_kernel_audit_performed','whole694_endpoint_accepted',
                    'usable_as_origin','proof_acceptance','full_port_complete'):
            require(candidate[key]is False,'V12 diagnostic review widens acceptance '+key)
    require(same_json(root_candidate['collection'],peer_candidate['collection']) and
            same_json(root_candidate['receipt'],peer_candidate['receipt']),
            'V12 isolated candidate reviews must bind the same real diagnostic')
    for value in (promotion['canonical_source'],promotion['retained_before_source'],promotion['failed_build_source'],
                  {'path':V12_POOL_CANDIDATE,'sha256':V12_POOL_NEW},V12_CANDIDATE_SOURCE_REVIEW,
                  V12_V7_SOURCE_PEER,promotion['promotion_ready_recipe'],
                  root_candidate['collection'],root_candidate['receipt']):
        if hasattr(reader,'file'):reader.file(value['path'],value['sha256'])
        else:reader.bind(value['path'],value['sha256'],retain=False)
    return values



# Additive held V13 Preparation-only source migration.
V13_STATUS = 'SOURCE_CANDIDATE'
V13_STATIC_PROVENANCE = {'canonical_promotion': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/name-string-preparation-v7-canonical-source-promotion-v1.json',
                         'sha256': '72613becca21fbb5256cb23586ac39157d717acf36029977bba93b6dcbfe4296'},
 'v7_independent_preservation_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation7-preservation-independent-actual-review-v1.json',
                                        'sha256': 'a9b6f0d2cf19f246c9e3ba9bbff20e9f1b8208861af7f3c1ef682a6d1c6fc1e1'},
 'v7_preservation_collection': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation7-preservation-actual-v1/tool-terminal-collection.json',
                                'sha256': '9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034'},
 'v7_root_actual_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation7-preservation-root-actual-review-v1.json',
                           'sha256': '95a285b056af9e6e75697e90dc233f6505328175cd26d5f46ea6c40f6aabd7e2'},
 'v7_root_preservation_disposition': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation7-failure-preservation-root-disposition-v1.json',
                                      'sha256': '792d7bbcaca3536377628d7caf4ca5400697560f35e1760e07b6c143d08511da'},
 'v7_source_peer_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation7-preservation-independent-source-review-v1.json',
                           'sha256': 'a97d7afe23cecaefbb781e9beede2b5a53530cefbfabd85444dbc5f25f80b0fa'},
 'v7_source_root_review': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-generation7-preservation-root-source-review-v1.json',
                           'sha256': '29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac'},
 'v7_whole_generation_manifest': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v7/archive-manifest.json',
                                  'sha256': 'f94208a8a8c48a1c6ab5bd6cca0433a5056aa3ea99e52b9082beb189143fe081'}}
V13_PREP_SOURCE = '/workspace/conleche-to-hol-rocq/rocq/AguaLArenaNameStringPromotionPreparation.v'
V13_PREP_OLD = 'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
V13_PREP_NEW = 'ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7'
V13_PREP_BEFORE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/name-string-preparation-v7-syntax-candidate-v1/before.v'
V13_PREP_CANDIDATE = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/name-string-preparation-v7-syntax-candidate-v1/AguaLArenaNameStringPromotionPreparation.v'
V13_PREP_FAILED_SOURCE = '/workspace/.proof-native/linux-persistent-string-promotion-v7/AguaLArenaNameStringPromotionPreparation.v'
V13_PREP_MANIFEST = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v7/archive-manifest.json'
V13_ARCHIVE = {'bytes': 49276239,
 'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-failure-v7/whole-failed-generation.tar.gz',
 'sha256': '5e44d5f4d1eeaa14181cc6585461eb986d7c61d19b8c96b182c11a3211194ca3'}
V13_G7_TERMINAL_VARIANT = ('strict timed validator specialized for schema, actual default-separator stdout, and exact '
 'every-token-single-quoted shell encoding with independent argv split equality; original actual returns '
 'unchanged')
V13_PROMOTION_FIELDS = ['all_694_v8_current_source_pins_match',
 'candidate_compiled',
 'candidate_source',
 'canonical_promotion_executed',
 'canonical_source',
 'compiler_launch_authorized',
 'current_absence_observed',
 'current_sources',
 'every_other_byte_unchanged',
 'exact_one_closing_bracket_inserted',
 'failed_build_source',
 'failed_objects_reusable',
 'full_port_complete',
 'independent_actual_preservation',
 'independent_source_candidate_review',
 'insertion_byte_offset',
 'issuer',
 'physically_checked_current_source_bytes',
 'physically_checked_current_source_count',
 'proof_acceptance',
 'recorded_utc',
 'recursive_kernel_audit_performed',
 'retained_and_failed_sources_unchanged',
 'retained_before_source',
 'root_actual_preservation',
 'root_failure_preservation',
 'root_source_candidate_review',
 'schema',
 'shared_lock_held_during_promotion_and_rehash',
 'usable_as_origin',
 'v8_independent_source_review',
 'v8_pins',
 'v8_plan',
 'whole694_endpoint_accepted']
V13_FAILED_COLLECTION = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json',
 'sha256': '643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c'}
V13_FROZEN_V12 = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launcher-candidate-v12.json',
 'sha256': '23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76'}
V13_V8_RECIPE = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-launch-candidate-v8.json',
 'sha256': '5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b'}
V13_V8_PLAN = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-linux-dependencies-v8.json',
 'sha256': '33f59918d404e1f7e109fffd38c01be631e65ec4b442a7c4f1322dd3d1a7377a'}
V13_V8_PINS = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-linux-source-pins-v8.json',
 'sha256': '5163d2db450ef8d77626bb764895efe8a1e6ead579380745b2cbda62808da383'}
V13_V8_SOURCE_PEER = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-launch-source-v8/independent-review-v1/review.json',
 'sha256': '83af3b46a912dc476c7beeca1dd9889fb62a9e7fafff60f76a0e3ade97e25fbd'}
V13_CANDIDATE_ROOT_SOURCE = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/name-string-preparation-v7-syntax-root-source-review-v1.json',
 'sha256': '81d3d0c9744f7a9552b28fcdeb18e76d31305348bde712dfb2342de753ac16c8'}
V13_CANDIDATE_PEER_SOURCE = {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/name-string-preparation-v7-syntax-independent-v1/observations.json',
 'sha256': 'cfa62f8bf61fdc790813f612e8c1dc7f9dda532aebcdfab57daf8269058f1f43'}
V13_INERT_V8_ANCHORS = {'canonical_promotion': None,
 'complete_post_disposition_history': None,
 'fresh_one_shot_gate': None,
 'fresh_root_absence': None,
 'independent_final_boundary_review': None,
 'v7_independent_preservation_review': None,
 'v7_preservation_collections': None,
 'v7_root_preservation_disposition': None,
 'v7_whole_generation_manifest': None,
 'v8_guard_source_review': None,
 'v8_outer_source_review': None}


def _v13_verify_current_recipe(snapshot, recovery, historical, loop_provenance, pool_provenance, new_pool_provenance, preparation_provenance):
    """Exact successor core; public entry first validates completed static provenance."""
    require(recovery['schema']=='persistent_string_promotion_recovery_source_plan_v13' and
            same_json(recovery['current_recipe'],V13_V8_RECIPE) and
            same_json(recovery['recipe'],V13_V8_RECIPE), 'V13 exact V8 recipe selection')
    old_recovery=v10_doc(snapshot,V13_FROZEN_V12)
    # Only old Preparation reads are redirected. Frozen V12 retains its
    # existing Pool5167/31b and Loop historical source selectors.
    prior,old_recipe=v12_verify_current_recipe(
        V13PreparationHistoricalSourceView(snapshot,'snapshot',preparation_provenance),
        old_recovery,historical,loop_provenance,pool_provenance,new_pool_provenance)
    recipe=v10_doc(snapshot,V13_V8_RECIPE)
    require(recipe['schema']=='persistent_string_promotion_v8_recovery_source_plan_v1','V13 V8 schema')
    require(same_json(recipe['actual_anchors'],V13_INERT_V8_ANCHORS),'V13 exact eleven null source anchors')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'actual_job_started','proof_tools_executed','proof_lock_acquired',
                'failed_v4_generation_reusable_or_accepted','failed_v5_generation_reusable_or_accepted','failed_v6_generation_reusable_or_accepted',
                'failed_v7_generation_reusable_or_accepted','diagnostic_artifacts_reusable_or_accepted',
                'current_canonical_matches_candidate_pins','current_process_union_established'):
        require(recipe[key] is False,'V13 inert recipe field '+key)
    require(recipe['status']=='inert_pending_whole_V7_preservation_root_canonical_promotion_and_fresh_dispatch','V13 inert status')
    require(same_json(recipe['resource_contract'],old_recipe['resource_contract']) and
            same_json(recipe['producer'],old_recipe['producer']) and
            same_json(recipe['baseline_partial_result'],old_recipe['baseline_partial_result']),
            'V13 unchanged producer/original origin/complete resource policy')
    require(type(recipe['expected_reuse']) is int and recipe['expected_reuse']==577 and
            type(recipe['expected_fresh']) is int and recipe['expected_fresh']==117 and
            type(recipe['source_modules']) is int and recipe['source_modules']==694 and
            type(recipe['expected_recursive_kernel_modules']) is int and recipe['expected_recursive_kernel_modules']==694 and
            type(recipe['import_edges']) is int and recipe['import_edges']==6675,'V13 exact closure sizes')
    destinations={'build':'/workspace/.proof-native/linux-persistent-string-promotion-v8',
      'log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v8.log',
      'outer_evidence':str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v8'),
      'boundary_outputs':str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v8')}
    require(same_json(recipe['destinations'],destinations),'V13 exact unused V8 destinations')
    concrete=v10_doc(snapshot,recipe['concrete_recipe']);request=v10_doc(snapshot,recipe['expected_request'])
    require(concrete['schema']=='persistent_string_promotion_v8_inert_recipe_v1' and concrete['cwd']==str(ROOT) and
            same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and
            same_json(concrete['resource_contract'],recipe['resource_contract']) and
            same_json(concrete['python_historical_identity'],old_recipe['python']) and
            concrete['shared_proof_lock']=='/workspace/.proof-linux/proof.lock','V13 concrete policy/identity')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready',
                'serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created',
                'python_identity_rechecked_now','current_canonical_matches_candidate_pins'):
        require(concrete[key] is False,'V13 inert concrete field '+key)
    for key in ('producer','plan','pins','expected_request','pending_source_substitution'):
        require(same_json(concrete[key],recipe[key]),'V13 concrete descriptor '+key)
    for key,other in (('fresh_build','build'),('proposed_outer_log','log'),('proposed_outer_evidence','outer_evidence'),('proposed_boundary_outputs','boundary_outputs')):
        require(concrete[key]==destinations[other],'V13 concrete destination '+key)
    old_request=v10_doc(snapshot,old_recipe['expected_request'])
    expected=dict(old_request);expected.update(build=destinations['build'],plan=recipe['plan']['path'],source_pins=recipe['pins']['path'])
    require(same_json(request,expected),'V13 request changes only three paths')
    raw=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    require(hashlib.sha256(raw).hexdigest()==recipe['expected_request']['sha256'],'V13 literal request bytes')
    argv=list(old_recipe['command_argv'])
    for flag,path in (('--build',request['build']),('--plan',request['plan']),('--source-pins',request['source_pins'])):
        require(argv.count(flag)==1,'V13 unique producer flag');argv[argv.index(flag)+1]=path
    require(same_json(argv,recipe['command_argv']) and same_json(argv,concrete['producer_argv']) and
            same_json(argv,recovery['command_argv']) and same_json(recipe['resource_contract'],recovery['resource_contract']),
            'V13 exact unchanged producer argv and resource frame')
    delta=v10_doc(snapshot,recipe['source_delta']);new_plan=v10_doc(snapshot,recipe['plan']);new_pins=v10_doc(snapshot,recipe['pins'])
    old_plan=v10_doc(snapshot,old_recipe['plan']);old_pins=v10_doc(snapshot,old_recipe['pins'])
    require(delta['schema']=='persistent_string_promotion_v8_source_delta_v1' and
            delta['only_changed_module']=='AguaLArenaNameStringPromotionPreparation' and delta['old_source_sha256']==V13_PREP_OLD and
            delta['new_source_sha256']==V13_PREP_NEW and delta['unchanged_Loop_sha256']==V10_NEW_SHA and
            delta['unchanged_PoolCopy0_sha256']==V12_POOL_NEW and
            delta['all_other_source_hashes_and_imports_unchanged'] is True,'V13 one exact Preparation delta')
    for key,value in (('old_plan',old_recipe['plan']),('old_pins',old_recipe['pins']),('new_plan',recipe['plan']),('new_pins',recipe['pins']),('pending_source_substitution',recipe['pending_source_substitution'])):
        require(same_json(delta[key],value),'V13 chained delta descriptor '+key)
    for key in ('canonical_source_replaced','current_canonical_matches_candidate_pins','proof_acceptance','full_port_complete'):
        require(delta[key] is False,'V13 historical inert delta flag '+key)
    expected_plan=json.loads(json.dumps(old_plan,allow_nan=False));expected_plan['modules']['AguaLArenaNameStringPromotionPreparation']['sha256']=V13_PREP_NEW
    expected_pins=dict(old_pins);expected_pins['AguaLArenaNameStringPromotionPreparation']=V13_PREP_NEW
    require(old_pins['AguaLArenaNameStringPromotionPreparation']==V13_PREP_OLD and old_pins['AguaLArenaPoolCopy0Loop']==V10_NEW_SHA and old_pins['AguaLArenaPoolCopy0']==V12_POOL_NEW and
            same_json(new_plan,expected_plan) and same_json(new_pins,expected_pins) and
            len(new_pins)==len(new_plan['modules'])==len(new_plan['order'])==694 and
            sum(len(row['imports'])for row in new_plan['modules'].values())==6675,
            'V13 all other693 module rows/order/imports unchanged')
    pending=v10_doc(snapshot,recipe['pending_source_substitution'])
    require(pending['schema']=='persistent_string_promotion_v8_pending_source_substitution_v1' and
            pending['module']=='AguaLArenaNameStringPromotionPreparation' and pending['canonical_path']==V13_PREP_SOURCE and
            pending['observed_canonical_sha256']==V13_PREP_OLD and pending['candidate_effective_sha256']==V13_PREP_NEW and
            same_json(pending['retained_before_source'],{'path':V13_PREP_BEFORE,'sha256':V13_PREP_OLD}) and
            pending['candidate_source']['path']==V13_PREP_CANDIDATE and
            pending['candidate_source']['sha256']==V13_PREP_NEW,'V13 exact inert pending source selection')
    require(pending['whole_failed_v7_preservation_pending']is True and pending['root_canonical_promotion_pending']is True and
            same_json(pending['root_syntax_source_review'],V13_CANDIDATE_ROOT_SOURCE) and
            same_json(pending['independent_syntax_source_review'],V13_CANDIDATE_PEER_SOURCE),
            'V13 frozen pending metadata remains historical; actual promotion is separately bound')
    for key in ('canonical_promoted','current_canonical_matches_candidate_pins','execution_authorization','proof_acceptance','full_port_complete','ready'):
        require(pending[key] is False,'V13 pending metadata is not promotion '+key)
    for value in (pending['retained_before_source'],pending['candidate_source'],pending['repair_freeze']):
        value=v10_ref(value);snapshot.file(value['path'],value['sha256'])
    reuse=v10_doc(snapshot,recipe['reuse_derivation']);old_reuse=v10_doc(snapshot,old_recipe['reuse_derivation'])
    for key,count in (('reuse_count',577),('fresh_count',117)):
        require(type(reuse[key]) is int and reuse[key]==count,'V13 exact original partition count')
    for key in ('reuse_in_new_topological_order','fresh_compile_in_order'):
        require(same_json(reuse[key],old_reuse[key]),'V13 exact original ordered partition')
    require(reuse['original_partial583_certificate_sha256']==old_recipe['baseline_partial_result']['sha256'],
            'V13 original partial583 certificate only')
    for key in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed',
                'failed_v4_artifacts_reusable','failed_v5_artifacts_reusable','failed_v6_artifacts_reusable',
                'failed_v7_artifacts_reusable','diagnostic_artifacts_reusable','proof_acceptance','full_port_complete'):
        require(reuse[key] is False,'V13 no failed-generation origin acceptance '+key)
    # These are real current canonical requests on the unwrapped reader.
    for name,row in new_plan['modules'].items():
        require(row['sha256']==new_pins[name],'V13 current plan/pins agreement')
        snapshot.file(ROOT/row['path'],row['sha256'])
    for value in (recipe['producer'],recipe['baseline_partial_result']):snapshot.file(value['path'],value['sha256'])
    current=v13_current_plan(prior,recovery,recipe)
    recipe=dict(recipe);recipe['python']=old_recipe['python']
    return current,recipe

def _v13_preparation_provenance(reader,history):
    """Require retained archive provenance before any old source redirection.

    This is an additional source-membership check. The complete unchanged
    later_history predicate still validates every job, receipt and preservation
    review; this function is never substituted for it.
    """
    require(type(history)is dict and type(history.get('jobs'))is list,'V13 Preparation explicit retained job history')
    v10_rejected_fixture(reader,history)
    jobs=[j for j in history['jobs'] if type(j)is dict and type(j.get('session_id'))is int and j['session_id']==48634]
    require(len(jobs)==1,'V13 Preparation exact failed V7 session required')
    job=jobs[0]
    require(job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1 and
            job['actual_command_count']==118 and type(job['actual_command_count'])is int and
            type(job['receipt_refs'])is list and len(job['receipt_refs'])==118 and
            job['all_command_receipts_listed']is True,'V13 Preparation complete failed V7 command history')
    record=v10_doc(reader,job['preservation'])
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
            type(record['failed_session'])is int and record['failed_session']==48634 and
            same_json(record['failed_collection'],job['collection']),'V13 Preparation failed generation preservation identity')
    for key in ('whole_generation_preserved','originals_unchanged'):require(record[key]is True,'V13 Preparation preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(record[key]is False,'V13 Preparation preservation cannot grant origin/proof authority')
    manifest_ref=v10_ref(record['whole_generation_manifest']);require(manifest_ref['path']==V13_PREP_MANIFEST,'V13 Preparation fixed whole V7 manifest path')
    manifest=v10_doc(reader,manifest_ref)
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v7' and
            type(manifest['outer_session'])is int and manifest['outer_session']==48634 and
            type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and
            manifest['source_before_sha256']==V13_PREP_OLD,'V13 Preparation archived failed source identity')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V13 Preparation archived generation incomplete')
    for key in ('usable_as_origin','kernel_executed','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V13 Preparation archived generation widens authority')
    archive=manifest['archive'];require(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and
            type(archive['bytes'])is int and archive['bytes']>0,'V13 Preparation whole archive descriptor')
    archive_ref=v10_ref({k:archive[k]for k in ('path','sha256')})
    parent=Path(V13_PREP_MANIFEST).parent
    require(archive_ref['path']==str(parent/'whole-failed-generation.tar.gz'),'V13 Preparation whole archive path')
    before_ref={'path':str(parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
    after_ref={'path':str(parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
    before=v10_doc(reader,before_ref);after=v10_doc(reader,after_ref)
    require(same_json(before,after),'V13 Preparation whole generation inventory changed')
    for name,path in [('generation/AguaLArenaNameStringPromotionPreparation.v',V13_PREP_FAILED_SOURCE),
                      ('controls/'+V13_PREP_SOURCE.lstrip('/'),V13_PREP_SOURCE)]:
        row=before.get(name)
        require(type(row)is dict and row.get('path')==path and row.get('kind')=='file' and
                row.get('sha256')==V13_PREP_OLD,'V13 Preparation missing exact historical source member')
    require(type(manifest['pins'])is dict and manifest['pins'].get(V13_PREP_SOURCE)==V13_PREP_OLD and
            manifest['pins'].get(V13_PREP_FAILED_SOURCE)==V13_PREP_OLD,'V13 Preparation manifest omits historical source pins')
    review=v10_doc(reader,record['independent_review'])
    require(review['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
            type(review['reviewer'])is str and review['reviewer'].strip() and review['reviewer']!='root' and
            same_json(review['whole_generation_manifest'],manifest_ref) and same_json(review['failed_collection'],job['collection']) and
            same_json(review['blocking_findings'],[]),'V13 Preparation independent preservation provenance')
    for key in ('whole_generation_preserved','originals_unchanged'):require(review[key]is True,'V13 Preparation independent preservation incomplete')
    for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(review[key]is False,'V13 Preparation independent preservation scope')
    require(type(review['checked_files'])is dict and all(review['checked_files'].get(v['path'])==v['sha256']
            for v in (manifest_ref,archive_ref,before_ref,after_ref)),'V13 Preparation preservation review omits archive/inventory provenance')
    return {'schema':'persistent_string_promotion_v13_preparation_historical_source_provenance_v1',
            'manifest':manifest_ref,'archive':archive_ref,
            'before_source':{'path':V13_PREP_BEFORE,'sha256':V13_PREP_OLD}}

class V13PreparationHistoricalSourceView:
    """One historical expected-digest substitution, never a physical alias."""
    def __init__(self,reader,mode,provenance):
        require(mode in ('bound','snapshot'),'V13 Preparation explicit reader interface')
        require(type(provenance)is dict and set(provenance)=={'schema','manifest','archive','before_source'} and
                provenance['schema']=='persistent_string_promotion_v13_preparation_historical_source_provenance_v1' and
                same_json(provenance['before_source'],{'path':V13_PREP_BEFORE,'sha256':V13_PREP_OLD}) and
                v10_ref(provenance['manifest'])['path']==V13_PREP_MANIFEST and
                v10_ref(provenance['archive'])['path']==str(Path(V13_PREP_MANIFEST).parent/'whole-failed-generation.tar.gz'),
                'V13 Preparation exact archived historical-source provenance required')
        self.reader=reader;self.mode=mode
        self.file(V13_PREP_BEFORE,V13_PREP_OLD)
        self.file(provenance['archive']['path'],provenance['archive']['sha256'])
    def selected(self,path,digest):
        path=str(path)
        if path==V13_PREP_SOURCE:
            require(digest==V13_PREP_OLD and type(digest)is str,'V13 Preparation historical source requires exact old digest')
            return V13_PREP_BEFORE
        require(path!=V13_PREP_BEFORE or digest==V13_PREP_OLD,'V13 Preparation retained source digest differs')
        return path
    def file(self,path,digest=None):
        selected=self.selected(path,digest)
        if self.mode=='bound':self.reader.bind(selected,digest,retain=False);return digest
        return self.reader.file(selected,digest)
    def bind(self,path,digest,retain=True,gate=False):
        require(self.mode=='bound' and gate is False,'V13 Preparation historical view only supports ordinary bound inputs')
        return self.reader.bind(self.selected(path,digest),digest,retain=retain,gate=False)
    def json(self,path,digest=None):return self.reader.json(self.selected(path,digest),digest)
    def descriptor(self,value):value=v10_ref(value);return self.json(value['path'],value['sha256'])
    def map(self,values):
        require(type(values)is dict,'V13 Preparation explicit historical map')
        for path,digest in values.items():self.file(path,digest)

def v13_current_plan(historical,recovery,recipe):
    """Only current source/recipe fields change; predecessor evidence is preserved."""
    require(same_json(recovery['recipe'],recovery['current_recipe']) and
            recipe['schema']=='persistent_string_promotion_v8_recovery_source_plan_v1','V13 fixed V8 recipe')
    answer=dict(historical)
    answer.update(recipe=recovery['current_recipe'],concrete_recipe=recipe['concrete_recipe'],
        command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],
        build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],
        outer_evidence=recipe['destinations']['outer_evidence'])
    require(same_json(answer['resource_contract'],recipe['resource_contract']) and
            answer['driver_sha256']==recipe['producer']['sha256'] and
            answer['partial_certificate_sha256']==recipe['baseline_partial_result']['sha256'] and
            answer['expected_reuse']==recipe['expected_reuse']==577 and
            answer['expected_fresh']==recipe['expected_fresh']==117,'V13 preserved producer/origin/resources')
    return answer

def v13_preparation_provenance(reader,history):
    v13_static_provenance(reader)
    result=_v13_preparation_provenance(reader,history)
    require(same_json(result['manifest'],V13_STATIC_PROVENANCE['v7_whole_generation_manifest']),
            'V13 history must bind the same completed G7 preservation')
    return result

def v13_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance):
    v13_static_provenance(snapshot)
    require(same_json(preparation_provenance['manifest'],V13_STATIC_PROVENANCE['v7_whole_generation_manifest']),
            'V13 current recipe requires exact Preparation archive provenance')
    return _v13_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance,preparation_provenance)


def v13_require_activation():
    require(V13_STATUS=='SOURCE_CANDIDATE' and set(V13_STATIC_PROVENANCE)=={
        'canonical_promotion','v7_root_preservation_disposition','v7_independent_preservation_review',
        'v7_whole_generation_manifest','v7_preservation_collection','v7_root_actual_review',
        'v7_source_root_review','v7_source_peer_review'} and
        all(value is not None for value in V13_STATIC_PROVENANCE.values()),
        'HELD V13: completed Preparation preservation and canonical promotion required')
    for value in V13_STATIC_PROVENANCE.values():v10_ref(value)

def v13_static_provenance(reader):
    """Completed source/archive provenance only; no future gate or proof authority."""
    v13_require_activation()
    values={key:v10_doc(reader,value) for key,value in V13_STATIC_PROVENANCE.items()}
    record=values['v7_root_preservation_disposition'];peer=values['v7_independent_preservation_review']
    require(type(record)is dict and set(record)==set('schema issuer recorded_utc failed_session failed_collection whole_generation_manifest whole_generation_preserved originals_unchanged usable_as_origin preserved_by_sessions independent_review proof_acceptance full_port_complete'.split()),
            'V13 exact root G7 preservation envelope')
    require(record['schema']=='persistent_string_promotion_later_failure_preservation_v7' and record['issuer']=='root' and
        type(record['failed_session'])is int and record['failed_session']==48634 and
        same_json(record['failed_collection'],V13_FAILED_COLLECTION) and
        same_json(record['preserved_by_sessions'],[87576]) and
        same_json(record['whole_generation_manifest'],V13_STATIC_PROVENANCE['v7_whole_generation_manifest']) and
        same_json(record['independent_review'],V13_STATIC_PROVENANCE['v7_independent_preservation_review']),
        'V13 exact failed48634 and preserving87576 links')
    require(type(peer)is dict and set(peer)==set('schema reviewer recorded_utc failed_collection whole_generation_manifest preservation_collections checked_files whole_generation_preserved originals_unchanged usable_as_origin blocking_findings proof_acceptance full_port_complete'.split()) and
        peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7' and
        type(peer['reviewer'])is str and peer['reviewer'].strip() and peer['reviewer']!='root' and
        same_json(peer['failed_collection'],V13_FAILED_COLLECTION) and same_json(peer['whole_generation_manifest'],record['whole_generation_manifest']) and
        same_json(peer['preservation_collections'],[V13_STATIC_PROVENANCE['v7_preservation_collection']]) and same_json(peer['blocking_findings'],[]),
        'V13 exact independent G7 preservation envelope')
    for value in (record,peer):
        for key in ('whole_generation_preserved','originals_unchanged'):require(value[key]is True,'V13 preservation incomplete '+key)
        for key in ('usable_as_origin','proof_acceptance','full_port_complete'):require(value[key]is False,'V13 preservation scope '+key)
    manifest=values['v7_whole_generation_manifest']
    require(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v7' and
        type(manifest['outer_session'])is int and manifest['outer_session']==48634 and
        type(manifest['outer_exit_code'])is int and manifest['outer_exit_code']==1 and manifest['source_before_sha256']==V13_PREP_OLD and
        same_json(manifest['archive'],V13_ARCHIVE) and manifest['members']==13392 and
        manifest['successful_markers']==692 and manifest['original_partial_reuse']==577 and manifest['fresh_compiles']==115,
        'V13 exact preserved G7 archive and failed progress')
    for key in ('whole_generation_preserved','originals_unchanged','single_gzip_envelope_crc_size_eof_checked'):
        require(manifest[key]is True,'V13 whole archive incomplete '+key)
    for key in ('kernel_executed','usable_as_origin','proof_acceptance','full_port_complete','fresh_absence_claimed_by_worker'):
        require(manifest[key]is False,'V13 preserved archive cannot accept proof/origin '+key)
    root=values['v7_root_actual_review']
    require(root['schema']=='promotion_generation7_preservation_root_actual_review_v1' and root['issuer']=='root' and
        type(root['actual_tool_session'])is int and root['actual_tool_session']==87576 and
        type(root['actual_terminal_exit_code'])is int and root['actual_terminal_exit_code']==0 and root['actual_terminal_chunk']=='9565ee' and
        root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['archive_digest_rechecked']is True and
        root['archive_independently_decoded_by_root']is False and same_json(root['archive'],V13_ARCHIVE) and
        root['archive_manifest_sha256']==V13_STATIC_PROVENANCE['v7_whole_generation_manifest']['sha256'] and
        root['whole_failed_generation_preserved']is True and root['originals_unchanged_during_preservation']is True and
        root['per_poll_local_recorded_utc_available']is True and root['per_poll_clock_chronology_claimed']is True and
        root['terminal_validation_variant']==V13_G7_TERMINAL_VARIANT,
        'V13 completed exact G7 root actual review and narrow raw-command encoding scope')
    for key in ('current_absence_observed_by_this_review','failed_generation_usable_as_origin','kernel_audit_performed','proof_acceptance','full_port_complete'):
        require(root[key]is False,'V13 actual preservation review scope '+key)
    archive_ref={'path':V13_ARCHIVE['path'],'sha256':V13_ARCHIVE['sha256']}
    for value in (V13_FAILED_COLLECTION,V13_STATIC_PROVENANCE['v7_whole_generation_manifest'],V13_STATIC_PROVENANCE['v7_preservation_collection'],archive_ref):
        require(type(peer['checked_files'])is dict and peer['checked_files'].get(value['path'])==value['sha256'],'V13 peer omitted required archive anchor')
    source=values['v7_source_root_review'];source_peer=values['v7_source_peer_review']
    require(source['schema']=='persistent_string_promotion_generation7_preservation_root_source_review_v1' and source['issuer']=='root' and
        source['source_review_passed']is True and source['actual_preservation_authorized_after_fresh_serial_admission']is True and
        same_json(source['independent_review'],V13_STATIC_PROVENANCE['v7_source_peer_review']) and
        source_peer['schema']=='persistent_string_promotion_generation7_preservation_independent_source_review_v1' and
        source_peer['source_review_passed']is True and same_json(source_peer['blocking_findings'],[]) and
        source['compiler_launch_authorized']is False and source_peer['execution_authorization']is False,
        'V13 archive source clearances retain limited authority')
    for value in (source,source_peer):
        for key in ('proof_acceptance','full_port_complete'):require(value[key]is False,'V13 archive source cannot accept proof '+key)
    promotion=values['canonical_promotion']
    require(type(promotion)is dict and sorted(promotion)==V13_PROMOTION_FIELDS and
        promotion['schema']=='name_string_preparation_v7_canonical_source_promotion_v1' and promotion['issuer']=='root',
        'V13 exact canonical Preparation source promotion interface')
    for key in ('canonical_promotion_executed','exact_one_closing_bracket_inserted','every_other_byte_unchanged',
                'shared_lock_held_during_promotion_and_rehash','all_694_v8_current_source_pins_match','retained_and_failed_sources_unchanged'):
        require(promotion[key]is True,'V13 completed source-only promotion '+key)
    require(type(promotion['insertion_byte_offset'])is int and promotion['insertion_byte_offset']==6334 and
        type(promotion['physically_checked_current_source_count'])is int and promotion['physically_checked_current_source_count']==694,
        'V13 exact one-byte location and current source count')
    for key in ('candidate_compiled','recursive_kernel_audit_performed','whole694_endpoint_accepted','compiler_launch_authorized',
                'current_absence_observed','failed_objects_reusable','usable_as_origin','proof_acceptance','full_port_complete'):
        require(promotion[key]is False,'V13 source-only bracket promotion scope '+key)
    expected={'canonical_source':{'path':V13_PREP_SOURCE,'sha256':V13_PREP_NEW},
        'candidate_source':{'path':V13_PREP_CANDIDATE,'sha256':V13_PREP_NEW},
        'retained_before_source':{'path':V13_PREP_BEFORE,'sha256':V13_PREP_OLD},
        'failed_build_source':{'path':V13_PREP_FAILED_SOURCE,'sha256':V13_PREP_OLD},
        'root_failure_preservation':V13_STATIC_PROVENANCE['v7_root_preservation_disposition'],
        'root_actual_preservation':V13_STATIC_PROVENANCE['v7_root_actual_review'],
        'independent_actual_preservation':V13_STATIC_PROVENANCE['v7_independent_preservation_review'],
        'root_source_candidate_review':V13_CANDIDATE_ROOT_SOURCE,'independent_source_candidate_review':V13_CANDIDATE_PEER_SOURCE,
        'v8_independent_source_review':V13_V8_SOURCE_PEER,'v8_plan':V13_V8_PLAN,'v8_pins':V13_V8_PINS}
    for key,value in expected.items():require(same_json(promotion[key],value),'V13 exact promotion anchor '+key)
    plan=v10_doc(reader,V13_V8_PLAN);pins=v10_doc(reader,V13_V8_PINS);current=promotion['current_sources']
    require(type(current)is dict and set(current)==set(plan['modules'])==set(pins) and len(current)==694,
        'V13 exact module-indexed physical source census')
    total=0
    for name,row in plan['modules'].items():
        value=current[name]
        require(type(value)is dict and set(value)=={'path','sha256','bytes'} and value['path']==str(ROOT/row['path']) and
            value['sha256']==row['sha256']==pins[name] and type(value['bytes'])is int and value['bytes']>=0,
            'V13 root physically checked current module '+name)
        total+=value['bytes']
    require(type(promotion['physically_checked_current_source_bytes'])is int and promotion['physically_checked_current_source_bytes']==total,
        'V13 root physical source-byte sum')
    candidate_root=v10_doc(reader,V13_CANDIDATE_ROOT_SOURCE);candidate_peer=v10_doc(reader,V13_CANDIDATE_PEER_SOURCE)
    require(candidate_root['schema']=='name_string_preparation_v7_syntax_root_source_review_v1' and candidate_root['issuer']=='root' and
        candidate_root['source_review_passed']is True and same_json(candidate_root['blocking_findings'],[]) and
        candidate_root['compiler_checked']is False and candidate_root['exact_one_closing_bracket_inserted']is True and
        candidate_root['every_other_byte_unchanged']is True and same_json(candidate_root['candidate'],expected['candidate_source']) and
        same_json(candidate_root['independent_review'],V13_CANDIDATE_PEER_SOURCE) and candidate_peer['source_only_review_passed']is True,
        'V13 reviewed one-bracket syntax candidate is not compiled acceptance')
    for value in (candidate_root,candidate_peer):
        for key in ('proof_acceptance','full_port_complete'):require(value[key]is False,'V13 syntax review cannot accept proof '+key)
    for value in (expected['canonical_source'],expected['candidate_source'],expected['retained_before_source'],expected['failed_build_source'],V13_V8_SOURCE_PEER):
        if hasattr(reader,'file'):reader.file(value['path'],value['sha256'])
        else:reader.bind(value['path'],value['sha256'],retain=False)
    return values

