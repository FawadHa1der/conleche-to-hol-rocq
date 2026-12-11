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
