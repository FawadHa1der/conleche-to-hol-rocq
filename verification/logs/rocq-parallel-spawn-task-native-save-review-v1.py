"""Read-only Main4426 candidate audit. No recorder, Git, compiler or kernel launch."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-spawn-task'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='d728946f2c849771a44b3d4ad1d79ad5c61f48718baf80f46b74d8aba2ed95f3';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
assert not (R/p['checkpoint']).exists() and not (R/p['post_prepare_receipt']).exists() and not (R/p['stage_file']).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==59
assert not set(p['source_only_excluded'])&set(p['exact_stage_paths'])
assert p['expected_git_head_reported_by_root']=='ed8744cdac20373261f43650483ee3e65bee7e20'
cp=load(p['outputs'][p['checkpoint']]['candidate']);priorpath=R/cp['prior_identity_check']['checkpoint'];prior=load(priorpath)
assert sha(priorpath)==cp['prior_identity_check']['checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602'
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='a66a1ddbd6551fd81d2d3b559d7c688187e8faf4a4db6018dde8a9706643cb15';raw=load(rawp)
assert cp['objects']=={**prior['objects'],**raw['new_objects']} and cp['module_count']==len(cp['objects'])==4426 and len(prior['objects'])==4424
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty'] and not raw['resource_stop'] and raw['monitor_error'] is None
assert cp['assumption_categories']=='all four empty' and cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required'] and cp['full_port_complete'] is False
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(cp['kernel_seconds'],cp['peak_rss_kib'],cp['kernel_minimum_system_memory_free_percentage'])==(23.69,3890048,83)
assert cp['kernel_helper_terminal_status_reported_by_root']=={'session':37884,'exit_code':0,'reaped':True}
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']=='ec118365f1a1e2e5d524d10f24aa725ca7ea237d310aa68cf9d370a2b2fa1c1a'
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4426_KERNEL_AUDIT exit=0 seconds=23.69 peakKiB=3890048' in log.read_text() and not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
ap=R/cp['native_audit_proposal'];assert sha(ap)==cp['native_audit_proposal_sha256']==raw['proposal_sha256']=='1a82a6e632ff5f54d011d23cab491ae826b868ef89065c3a69d9fecae4c8337b';audit=load(ap)
assert cp['native_guards']==raw['guards']==audit['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert cp['kernel_command']==raw['command']==audit['command'] and raw['environment']==audit['native_environment'] and raw['environment']['OCAMLRUNPARAM']=='o=20'
assert cp['installed_library_inventory']==prior['installed_library_inventory']
assert cp['successful_firstcheck_evidence']==audit['firstcheck_records'] and cp['compile_evidence_kind']==audit['firstcheck_evidence_kind']
assert cp['compile_seconds']==35.68 and cp['compile_peak_rss_kib']==11937328
assert cp['files']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in raw['new_objects'].items()},**p['proposed_registration_sha256']}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['scope']==p['scope'] and cp['historical_source_status_correction']==p['historical_status_correction']
for phrase in ['constructed successful-flush erasure witness, not a derived full driver trace','CommitReady','reader-only interval remains explicit','Native reference/task/shared-object identity','noMark=true','actor separation']:
 assert phrase in cp['scope'],phrase
for phrase in ['strict builder with exit 0','metadata wrapper exited 1','original attempt2 receipt remains absent','Reference is byte-unchanged']:
 assert phrase in cp['historical_source_status_correction'],phrase
assert cp['explicit_remaining_boundaries']==audit['explicit_remaining_boundaries']
# The accepted audit helper's review-only branch exits before all kernel/process creation.
readback=subprocess.run(audit['review_invocation'],capture_output=True,text=True,check=True)
assert readback.stdout=='MAIN4426_METADATA_ONLY_PASS:4424 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n' and not readback.stderr
# A separate reconstruction verifies the compiler0/wrapper1 evidence without creating its missing receipt.
assert not Path(audit['original_missing_firstcheck_receipt']).exists()
reviewpath=Path(audit['terminal_reconstruction_reviewer']);assert sha(reviewpath)==audit['terminal_reconstruction_reviewer_sha256']
terminal=Path(str(out)+'.terminal-recheck.json');assert not terminal.exists()
subprocess.run([audit['review_invocation'][0],str(reviewpath),'--output',str(terminal)],capture_output=True,text=True,check=True)
assert sha(terminal)==audit['terminal_reconstruction_sha256']=='2dfab3bbdb5d1ce0097bb70f334fc17835fbba1f757955708164aa56fe4fe73b'
t=load(terminal);assert t['strict_builder_exit_code']==0 and t['wrapper_exit_code']==1 and t['strict_builder_exited_and_reaped'] and t['wrapper_exited_and_reaped'] and t['original_wrapper_receipt_absent']
assert cp['local_build_terminal_distinction']=={'strict_builder_exit_code':0,'wrapper_exit_code':1,'original_attempt2_receipt_absent':True,'terminal_reconstruction':audit['terminal_reconstruction'],'terminal_reconstruction_sha256':audit['terminal_reconstruction_sha256'],'root_final_source_review':audit['root_final_source_review'],'root_final_source_review_sha256':audit['root_final_source_review_sha256']}
assert sha(audit['root_final_source_review'])==audit['root_final_source_review_sha256']=='afc603a4c29768a5ce444f06c6116ddbd008b7bf62aceabba93c5a66d5b34c76'
failed=load(L/(S+'-firstcheck-attempt1-checkpoint.json'));assert failed['helper_exited_and_reaped'] and failed['helper_exit_code']==1
for m in audit['new_modules']:
 original=(L/(S+'-attempt1-'+m+'.v')).read_text();current=(R/'rocq'/(m+'.v')).read_text()
 if m.endswith('State'):
  expected=original.replace('eapply updated_known;[exact Good| |reflexivity|].','eapply (updated_known(state workers ledger drain(X.Spawning time lane tasks)));[exact Good| |reflexivity|].',1)
  assert expected.count('eapply updated_known;[exact Good|intros birth Present;exact Present|exact Handle|exact Member].')==2
  expected=expected.replace('eapply updated_known;[exact Good|intros birth Present;exact Present|exact Handle|exact Member].','eapply (updated_known s);[exact Good|intros birth Present;exact Present|exact Handle|exact Member].')
 else:expected=original
 assert current==expected and (L/(S+'-attempt2-'+m+'.v')).read_text()==current,m
 assert all(line==line.rstrip(' \t') for line in current.splitlines()) and not current.endswith('\n\n')
# Shared files differ only in the listed additive fields and registration order.
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate'])
assert old['full_port_complete'] is False and new['full_port_complete'] is False and set(old)==set(new)
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert {k:v for k,v in new['latest_checks'].items() if k!='rocq_parallel_spawn_task'}==old['latest_checks']
assert {k:v for k,v in new['current_checked_boundaries'].items() if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items() if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**p['proposed_registration_sha256']} and len(new['latest_rocq_source_sha256'])==4428
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']}
assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
status=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert status.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==status.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
mods=audit['new_modules'];s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelMainStoredDrain.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods));needle='  ConLeche.SourceParallelMainStoredDrain\n';assert s.count(needle)==1
s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
assert Path(p['outputs']['rocq/verify.sh']['candidate']).read_text()==s
assert Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text()==(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n'
for path,h in p['original_registration_sha256'].items():assert sha(R/path)==h==prior['files'][path]
for path,h in p['proposed_registration_sha256'].items():assert p['outputs'][path]['sha256']==h
for path in ['rocq/verify.sh','rocq/_CoqProject']:
 text=Path(p['outputs'][path]['candidate']).read_text();assert all(line==line.rstrip(' \t') for line in text.splitlines())
assert not Path(p['outputs']['rocq/verify.sh']['candidate']).read_text().endswith('\n\n')
assert (R/'rocq/_CoqProject').read_text().endswith('\n\n') and Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text().endswith('\n\n')
# Exact recorder derivative; no new save protocol or broad staging.
oldrec=R/p['accepted_recorder_template'];assert sha(oldrec)==p['accepted_recorder_template_sha256']=='8ac2e1ebbbd9df7401779a115a9141d9f998607e2a08b203c14fb760b14b33ce'
expected=oldrec.read_text().replace('rocq-parallel-main-stored-drain',S).replace('833ecc8de1414ccea3eb755a4e389298b2dfa77e04d0e286955c450299ecb694',sha(P))
expected=expected.replace('4426','__INPUTS__').replace('4424','4426').replace('__INPUTS__','4428').replace('==62','==59')
expected=expected.replace('SourceTypedRefReadOnlyValue','SourceParallelSpawnTaskState').replace('SourceParallelMainStoredDrain','SourceParallelSpawnTaskReference').replace('Check typed Main drain registration and stored task replies','Check coupled spawn task state and drain reference invariants')
rec=Path(p['recorder']);assert rec.read_text()==expected;ast.parse(expected)
assert 'unrelated_hol_index_mismatches' not in p and 'no unrelated global mismatch or repair claimed' in p['global_index_scope']
result={'status':'main4426_host_only_acceptance_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(rec),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_outputs':{path:row['sha256'] for path,row in p['outputs'].items()},'exact_stage_paths':59,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'prior_pairs':4424,'new_pairs':2,'all_pairs':4426,'source_registration_inputs':4428,'libraries':703,'native_artifacts':3705,'kernel_seconds':23.69,'kernel_peak_rss_kib':3890048,'kernel_minimum_memory_free_percentage':83,'kernel_all_four_categories_empty':True,'exact_accepted_recorder_derivative':True,'three_proof_arguments_only_Reference_unchanged':True,'compiler0_wrapper1_missing_receipt_preserved':True,'terminal_reconstruction_sha256':sha(terminal),'raw_logs_byte_exact_source_registration_whitespace_checked':True,'RESULTS_only_declared_fields_changed':True,'other_x64_HOL_status_preserved':True,'unrelated_global_index_match_claim':False,'driver_native_marking_and_termination_gaps_explicit':True,'uncompiled_Order_and_primitive_design_excluded':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recording_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
