"""Read-only verification of scoped main4420 checkpoint/registration/status candidates; no Git or proof execution."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-install-spawn-prefix'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='1ab5e5df473628e0f1ab11558cc9b7c411e566eba801718f7f7090407a6d0fa1';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
assert not(R/p['checkpoint']).exists()and not(R/p['post_prepare_receipt']).exists()and not(R/p['stage_file']).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==76
cp=load(p['outputs'][p['checkpoint']]['candidate']);prior=load(R/cp['prior_identity_check']['checkpoint']);assert sha(R/cp['prior_identity_check']['checkpoint'])==cp['prior_identity_check']['checkpoint_sha256']
assert cp['objects']=={**prior['objects'],**load(L/(S+'-native-kernel-attempt1-receipt.json'))['new_objects']}
assert cp['module_count']==len(cp['objects'])==4420 and len(prior['objects'])==4418 and cp['assumption_categories']=='all four empty'
assert cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required']and cp['full_port_complete']is False
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='278ab727a44231a727ce4662d5fb4926d98d5ce220960be38f35cdc9467bc5e6';raw=load(rawp)
assert raw['exit_code']==0 and raw['checker_exited_and_reaped']and raw['all_four_assumption_categories_empty']and not raw['resource_stop']and raw['monitor_error']is None
assert raw['seconds']==cp['kernel_seconds']==19.65 and raw['peak_rss_kib']==cp['peak_rss_kib']==2982864 and raw['minimum_host_memory_free_percentage']==cp['kernel_minimum_system_memory_free_percentage']==82
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4420_KERNEL_AUDIT exit=0 seconds=19.65 peakKiB=2982864'in log.read_text()
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
proposal=load(R/cp['native_audit_proposal']);assert sha(R/cp['native_audit_proposal'])==cp['native_audit_proposal_sha256']==raw['proposal_sha256']
assert cp['native_guards']==raw['guards']==proposal['guards'] and cp['kernel_command']==raw['command']==proposal['command']
assert cp['files']=={**{'rocq/'+m+'.v':r['source_sha256']for m,r in raw['new_objects'].items()},**proposal['proposed_registration_files']}
assert cp['installed_library_inventory']==prior['installed_library_inventory']
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['historical_source_status_correction']==p['historical_status_correction'] and 'uncompiled'in cp['historical_source_status_correction'] and 'attempt3 successfully compiled both'in cp['historical_source_status_correction']
assert cp['explicit_remaining_boundaries']==[s for s in proposal['explicit_remaining_boundaries']if not s.startswith('Proof bodies are authored but uncompiled.')]
assert 'marker'not in cp['scope'].lower() # no new execution markers substituted for kernel evidence
# The kernel helper's metadata-only path revalidates all4420 pairs,703 libraries and3705 native inputs, then exits before proof work.
readback=subprocess.run(proposal['review_invocation'],capture_output=True,text=True,check=True)
assert 'MAIN4420_METADATA_ONLY_PASS:4418 exact prior pairs+2 preserved new pairs'in readback.stdout and not readback.stderr
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate']);assert old['full_port_complete']is False and new['full_port_complete']is False
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert set(new)==set(old)
assert {k:v for k,v in new['latest_checks'].items()if k!='rocq_parallel_install_spawn_prefix'}==old['latest_checks']
assert {k:v for k,v in new['current_checked_boundaries'].items()if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items()if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**proposal['source_files'],**proposal['proposed_registration_files']}
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']}
assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
oldstatus=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert oldstatus.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==oldstatus.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
for path in ['rocq/verify.sh','rocq/_CoqProject']:
 assert p['outputs'][path]['sha256']==proposal['proposed_registration_files'][path]
 assert Path(p['outputs'][path]['candidate']).read_bytes()==(Path(proposal['proposed_registration_directory'])/Path(path).name).read_bytes()
recorder=Path(p['recorder']);ast.parse(recorder.read_text());assert "choices=['prepare','commit']"in recorder.read_text()and "--proposal-sha256"in recorder.read_text()
assert 'Root reported four inherited unrelated HOL index mismatches'in p['unrelated_hol_index_mismatches']
result={'status':'main4420_host_only_additive_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(recorder),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_output_sha256':{path:row['sha256']for path,row in p['outputs'].items()},'exact_stage_paths':76,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'previous_source_object_pairs':4418,'new_source_object_pairs':2,'all_source_object_pairs':4420,'copied_libraries':703,'native_artifacts':3705,'kernel_seconds':19.65,'kernel_peak_rss_kib':2982864,'kernel_minimum_memory_free_percentage':82,'kernel_all_four_assumption_categories_empty':True,'only_declared_RESULTS_fields_changed':True,'other_x64_HOL_status_entries_preserved':True,'unrelated_global_index_match_claim':False,'prior_failed_versions_and_historical_source_status_preserved':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recorder_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
