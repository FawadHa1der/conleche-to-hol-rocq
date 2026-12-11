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
