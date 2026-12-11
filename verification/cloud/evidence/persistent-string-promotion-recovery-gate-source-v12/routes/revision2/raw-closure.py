V12_TIMING_ROOT_ACTUAL = {'path':CLOUD+'/pool-copy0-v6-timing-root-actual-review-v1.json',
    'sha256':'5f9fc370f6770b7e22296a9ff27b6189327a85e765a3fa7d2efe51122298ca0e'}
V12_TIMING_RAW_EVIDENCE = {
    'admission.json':'194c3b35c53028e72af3a2f963f5c0336b6b01996bb3e244f051ae19152dae98',
    'command.log':'3a5daa0cfe11d84cf089b71a658e3aa2521ad977e92bc177ddc48b64a1fe29d0',
    'request.json':'d55030010c6a4aaf6bd25b0f7636878b14f283f0df0797edb8e987c9d220e303',
    'samples.jsonl':'64f7a4f1c0b048903cd6ed60d05226809229615e57b4e07154ade6726906ed29'}

def v12_direct42707_raw_closure(inputs,spec,receipt,collection,observation,legacy,history):
    need(same(spec,V12_DIRECT_SPECS[42707]),'only exact failed timing diagnostic raw closure')
    root=inputs.doc(V12_TIMING_ROOT_ACTUAL)
    need(root['schema']=='pool_copy0_v6_timing_root_actual_review_v1'and root['issuer']=='root'and
         type(root['actual_tool_session'])is int and root['actual_tool_session']==42707 and
         type(root['actual_terminal_exit_code'])is int and root['actual_terminal_exit_code']==1 and
         type(root['compiler_exit_code'])is int and root['compiler_exit_code']==-15 and
         root['status']==receipt['status']=='resource_stopped'and root['failure']==receipt['failure']=='RuntimeError: wall time cap'and
         root['elapsed_seconds']==receipt['elapsed_seconds']==300.1148986480039 and
         same(root['receipt'],spec['receipt'])and same(root['collection'],spec['collection']),
         'exact42707 root actual terminal and receipt/collection/status bindings')
    need(root['full_actual_start_polls_terminal_verified']is True and root['all588_input_hashes_rechecked_after_run']is True and
         root['canonical_and_failed_source_unchanged']is True and root['copied_context_unchanged']is True and
         root['resource_samples']==2878,'exact retained raw evidence and unchanged copied-context review')
    flags(root,('compiled_object_produced','current_absence_observed','kernel_audit_accepted','usable_as_origin','proof_acceptance','full_port_complete'))
    need(same(receipt['stop_action'],[{'pid':140062,'signal':15,'start_ticks':5168069}])and
         same(root['new_worker_leader'],receipt['leader'])and
         same(root['new_control_rows'],observation['recorded_worker_ancestry'][1:-1]),
         'exact stopped identity and all four observed task controls')
    need(same(receipt['evidence_files'],V12_TIMING_RAW_EVIDENCE),'closed four direct raw evidence files and exact digests')
    pins=root['checked_files'];need(type(pins)is dict and bool(pins),'finite timing root checked map')
    for value in (spec['receipt'],spec['collection']):
        need(pins.get(value['path'])==value['sha256'],'timing root checked map omitted actual anchor')
    for name,sha in V12_TIMING_RAW_EVIDENCE.items():
        path=spec['attempt']+'/'+name
        need(pins.get(path)==sha,'timing root checked map omitted exact raw evidence '+name)
        inputs.raw({'path':path,'sha256':sha})
    v10_historical_checked_map(inputs,pins,legacy,history)
    need(utc(receipt['finished_utc'])<=utc(collection['recorded_utc'])<=utc(root['recorded_utc']),
         'timing actual root follows exact direct terminal')
