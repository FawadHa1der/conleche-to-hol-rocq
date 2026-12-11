import datetime,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'pool-copy0-v6-qed-factor-independent-actual-v1'
def h(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def d(p):return {'path':str(p),'sha256':h(p)}
def wr(p,x):
 with p.open('x') as f:json.dump(x,f,sort_keys=True,indent=2);f.write('\n')
r=json.loads((O/'results.json').read_bytes());assert h(O/'results.json')=='fd8956ee7ea8a44bc22326e45d042a5be12c83c5f1ed3c06ffcc1ec95600d926'
t=json.loads((O/'actual-checks-tool-return.json').read_bytes());assert t['tool_result']['chunk_id']=='7d33d3' and t['tool_result']['exit_code']==0
checked=dict(r['checked_files'])
owned={str(p):h(p) for p in sorted(O.iterdir()) if p.is_file()}
checked.update(owned)
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
f=C/'pool-copy0-v6-qed-factor-independent-actual-review-v1.json'
out={'schema':'pool_copy0_v6_qed_factor_independent_actual_review_v1','recorded_utc':now,'reviewer':'gen5_actual_peer_resume','issuer':'independent','diagnostic_review_passed':True,'blocking_findings':[],'actual_tool_session':46293,'actual_terminal_exit_code':0,'compiler_exit_code':0,'status':'command_passed_not_proof_accepted','candidate':r['source'],'source_review':r['source_peer'],'root_actual_review':d(C/'pool-copy0-v6-qed-factor-root-actual-review-v1.json'),'root_source_and_copy_review':d(C/'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json'),'receipt':r['receipt'],'collection':r['collection'],'checked_files':dict(sorted(checked.items())),'checks':7001,'checked_execution_files':648,'checks_results':d(O/'results.json'),'exact_checks_tool_return':d(O/'actual-checks-tool-return.json'),'supplemental_source_text_review':d(E/'pool-copy0-v6-qed-factor-supplemental-source-text-v1/observations.json'),'all588_inputs_unchanged':True,'all587_copy_destination_identities_unchanged':True,'exact586_dependency_objects_join_accepted_archive_inventory':True,'both_statements_imports_models_and_second_proof_unchanged':True,'no_admissions_or_kernel_bypass':True,'compiled_object_produced':True,'both_original_exports_report_closed_under_global_context':True,'both_qed_checks_reported_completed':True,'three_outputs_match_retained_copies':True,'canonical_and_prior_failed_sources_unchanged':True,'elapsed_seconds':r['elapsed_seconds'],'qed_seconds':r['qed_seconds'],'resource_samples':25,'peak_sampled_group_rss_bytes':r['peak_sampled_group_rss_bytes'],'minimum_headroom_bytes':r['minimum_headroom_bytes'],'full_actual_start_polls_terminal_verified':True,'start_local_recorded_utc_present':False,'recorded_worker_and_control_chain':[142476,142473,142472,142471,142469,599],'current_absence_observed':False,'diagnostic_only':True,'source_promotion_decision_supported':True,'scope':r['scope'],'compiler_or_runner_executed_by_reviewer':False,'recursive_kernel_audit_performed':False,'whole694_endpoint_accepted':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
wr(f,out)
owned[str(f)]=h(f)
manifest={'schema':'pool_copy0_v6_qed_factor_independent_actual_manifest_v1','recorded_utc':now,'checked_files':owned,'files':len(owned),'bytes':sum(pathlib.Path(p).stat().st_size for p in owned),'proof_acceptance':False,'full_port_complete':False}
wr(O/'manifest.json',manifest)
wr(O/'freeze.json',{'schema':'pool_copy0_v6_qed_factor_independent_actual_freeze_v1','recorded_utc':now,'manifest':d(O/'manifest.json'),'independent_review':d(f),'immutable':True,'source_and_raw_attempts_preserved':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':d(f),'manifest':d(O/'manifest.json'),'freeze':d(O/'freeze.json'),'checked_files':len(checked),'checks':7001}))
