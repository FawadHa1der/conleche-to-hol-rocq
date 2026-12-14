def validate_recollection(config,docs):
 refs=config['refs'];old=docs['original_collection'];new=docs['collection'];original_polls=[docs['original_poll1'],docs['original_poll']];new_polls=[docs['poll1'],docs['poll']];provenance=docs['recollection_provenance']
 need(set(old)==set(new)and len(old)==11 and old['start']==new['start']and old['collections']==original_polls and new['collections']==new_polls,'closed original and fresh full11 joins')
 for oldpoll,newpoll in zip(original_polls,new_polls):
  need(set(oldpoll)==set(newpoll)=={'tool','arguments','tool_result','recorded_utc'},'closed original and fresh polls')
  need({k:v for k,v in oldpoll.items()if k!='recorded_utc'}=={k:v for k,v in newpoll.items()if k!='recorded_utc'},'every original poll argument/result preserved')
 restored=dict(new);restored['recorded_utc']=old['recorded_utc'];restored['collections']=original_polls;need(restored==old,'every original collection value except wrapper timestamps preserved')
 need(provenance['schema']=='promotion_v13_retry_failure_retained_return_recollection_v1'and provenance['event_kind']=='fresh root recording of already retained actual returns','explicit fresh wrapper event kind')
 expected_originals={role:refs[target]for role,target in [('collection','original_collection'),('poll1','original_poll1'),('poll2','original_poll'),('start','start'),('outcome','outcome')]}
 need(provenance['original_inputs']==expected_originals,'exact five pinned original inputs')
 need(provenance['original_recorded_utc']=={'poll1':original_polls[0]['recorded_utc'],'poll2':original_polls[1]['recorded_utc'],'collection':old['recorded_utc']},'original clock-form text preserved')
 need(provenance['new_wrapper_recorded_utc']=={'poll1':new_polls[0]['recorded_utc'],'poll2':new_polls[1]['recorded_utc'],'collection':new['recorded_utc']},'actual new construction times join')
 for key in ['new_timestamps_are_original_call_return_instants','original_clock_precision_recovered_or_inferred','original_bytes_modified','tool_invocation_repeated','execution_authorization','proof_acceptance','full_port_complete','actual_full_preparation_accepted']:need(provenance[key]is False,'recollection no historical-time or authority claim '+key)
 need(provenance['original_actual_arguments_results_session_order_conserved']is True and type(provenance['actual_session'])is int and provenance['actual_session']==85836 and provenance['actual_terminal_chunk']=='f02e9f'and type(provenance['actual_terminal_exit_code'])is int and provenance['actual_terminal_exit_code']==1,'exact actual retained failure identity')
 expected_outputs={refs[role]['path']:{'sha256':refs[role]['sha256'],'bytes':refs[role]['bytes']}for role in ['poll1','poll','collection']}
 need(provenance['new_wrapper_files']==expected_outputs,'exact new wrapper hash/length map')
 need(utc(docs['outcome']['finished_utc'])<=utc(new_polls[0]['recorded_utc'])<=utc(new_polls[1]['recorded_utc'])<=utc(new['recorded_utc']),'fresh construction chronology; no old receipt-time inference')
 preserved=docs['preservation_inventory'];need(preserved['issuer']=='root'and preserved['actual_session']==85836 and type(preserved['actual_session'])is int and preserved['actual_exit_code']==1 and type(preserved['actual_exit_code'])is int,'actual root preservation identity')
 for key in ['execution_authorization','proof_acceptance','full_port_complete','failure_metadata_accepted','actual_full_preparation_accepted','current_process_absence_observed']:need(preserved[key]is False,'preservation does not grant acceptance '+key)
 need(preserved['original_clock_form_collection_wrappers_preserved']is True and preserved['exact_stdout_matches_persisted_failure_outcome']is True,'original preservation scope')
 for role in ['original_collection','original_poll1','original_poll','start','outcome']:
  ref=refs[role];need(preserved['artifacts'][ref['path']]=={'sha256':ref['sha256'],'bytes':ref['bytes']},'original artifact retained in root inventory '+role)
 root=docs['recollection_root'];need(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'root recollection source clearance');no_authority(root)
 for role in ['recollection_source','terminal_contract']:
  ref=refs[role];need(root['checked_files'][ref['path']]==ref['sha256'],'recollection root exact source pin '+role)
 need(root['strict_failure_chronology_and_parser_unchanged']is True and root['timestamps_are_new_construction_events_not_original_call_return_instants']is True and root['actual_failure_metadata_accepted']is False and root['actual_full_preparation_accepted']is False,'recollection root narrow scope')
 need(utc(root['recorded_utc'])<=utc(new_polls[0]['recorded_utc']),'root source review before fresh construction')
 receipt=docs['recollection_receipt'];need(set(receipt)=={'tool','arguments','result'}and receipt['tool']=='exec_command','exact actual recollection receipt envelope')
 args=receipt['arguments'];expected=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',refs['recollection_source']['path'],'--source-sha256',refs['recollection_source']['sha256']]
 need(args=={'cmd':shlex.join(expected),'workdir':ROOT,'yield_time_ms':1000,'max_output_tokens':3000},'exact reviewed root recollection invocation')
 result=receipt['result'];need(type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result and result['chunk_id']=='232f6f','actual synchronous recollection terminal')
 emitted=strict(result['output'].encode());expected_emitted={refs[role]['path']:{'sha256':refs[role]['sha256'],'bytes':refs[role]['bytes']}for role in ['poll1','poll','collection','recollection_provenance']}
 need(emitted['fresh_retained_wrappers']==expected_emitted and type(emitted['actual_original_session'])is int and emitted['actual_original_session']==85836 and type(emitted['actual_original_terminal_exit_code'])is int and emitted['actual_original_terminal_exit_code']==1,'actual root stdout joins all four wrappers')
 for key in ['actual_full_preparation_accepted','execution_authorization','proof_acceptance','full_port_complete','tool_invocation_repeated']:need(emitted[key]is False,'recollection actual stdout no authority '+key)
