"""Read-only acceptance-candidate review. No recorder, shared writes, Git or proof execution."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-worker-task-storage'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v3.json');assert sha(P)=='abdfcb8c305b1f223de2d0a32072dc39f6c894c833014fb89123f220a67003b8';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,h in p['preserved_v2_metadata_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
assert not(R/p['checkpoint']).exists()and not(R/p['post_prepare_receipt']).exists()and not(R/p['stage_file']).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==117
assert p['expected_git_head_reported_by_root']=='1d7f52e908a22cb38a0058d3a768cd5c6a368395'
cp=load(p['outputs'][p['checkpoint']]['candidate']);priorpath=R/cp['prior_identity_check']['checkpoint'];prior=load(priorpath);assert sha(priorpath)==cp['prior_identity_check']['checkpoint_sha256']=='0f44f34692cc89b8e5a511a2f5aee2fef3fe044c9ae320affb01fc36e6935c0c'
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='f006755ff19a1552e83bfeee46b1994c0a0c117ab21fd6eeff14e8b7773957a5';raw=load(rawp)
assert cp['objects']=={**prior['objects'],**raw['new_objects']}and cp['module_count']==len(cp['objects'])==4422 and len(prior['objects'])==4420
assert raw['exit_code']==0 and raw['checker_exited_and_reaped']and raw['all_four_assumption_categories_empty']and not raw['resource_stop']and raw['monitor_error']is None
assert cp['assumption_categories']=='all four empty'and cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required']and cp['full_port_complete']is False
assert(raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(cp['kernel_seconds'],cp['peak_rss_kib'],cp['kernel_minimum_system_memory_free_percentage'])==(22.63,3738320,81)
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4422_KERNEL_AUDIT exit=0 seconds=22.63 peakKiB=3738320'in log.read_text()and not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
proposalpath=R/cp['native_audit_proposal'];assert sha(proposalpath)==cp['native_audit_proposal_sha256']==raw['proposal_sha256'];audit=load(proposalpath)
assert cp['native_guards']==raw['guards']==audit['guards']and cp['kernel_command']==raw['command']==audit['command']and cp['installed_library_inventory']==prior['installed_library_inventory']
assert cp['successful_firstcheck_evidence']==audit['firstcheck_records']and cp['compile_evidence_kind']==audit['firstcheck_evidence_kind']
assert cp['compile_seconds']==33.46 and cp['compile_peak_rss_kib']==11603840
assert cp['files']=={**{'rocq/'+m+'.v':row['source_sha256']for m,row in raw['new_objects'].items()},**p['proposed_registration_sha256']}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['scope']==p['scope']and cp['historical_source_status_correction']==p['historical_status_correction']
assert 'noMark=true'in cp['scope']and 'Native task/shared-object identity'in cp['scope']and 'Main drain-reference transport'in cp['scope']
assert 'WorkerTaskStore passed its full local firstcheck in attempt3'in cp['historical_source_status_correction']and 'StoredTaskEffects passed in attempt6'in cp['historical_source_status_correction']
assert cp['explicit_remaining_boundaries']==audit['explicit_remaining_boundaries']
readback=subprocess.run(audit['review_invocation'],capture_output=True,text=True,check=True)
assert readback.stdout=='MAIN4422_METADATA_ONLY_PASS:4420 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n'and not readback.stderr
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate']);assert old['full_port_complete']is False and new['full_port_complete']is False
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
assert set(old)==set(new)
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert {k:v for k,v in new['latest_checks'].items()if k!='rocq_parallel_worker_task_storage'}==old['latest_checks']
assert {k:v for k,v in new['current_checked_boundaries'].items()if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items()if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**{'rocq/'+m+'.v':row['source_sha256']for m,row in cp['objects'].items()},**p['proposed_registration_sha256']}and len(new['latest_rocq_source_sha256'])==4424
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']};assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
oldstatus=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert oldstatus.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==oldstatus.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
mods=audit['new_modules'];s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelInstallSpawnPrefix.v\n';assert s.count(needle)==1;s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n'for m in mods));needle='  ConLeche.SourceParallelInstallSpawnPrefix\n';assert s.count(needle)==1;s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n'if i<len(mods)-1 else'\n')for i,m in enumerate(mods)))
assert Path(p['outputs']['rocq/verify.sh']['candidate']).read_text()==s
assert Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text()==(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n'for m in mods)+'\n'
for path,h in p['original_registration_sha256'].items():assert sha(R/path)==h==prior['files'][path]
for path,h in p['proposed_registration_sha256'].items():assert p['outputs'][path]['sha256']==h
# Exact v2 recorder derivative: new plan/counts, preserved metadata pins and scoped whitespace only.
oldrec=L/(S+'-native-record-v2.py');assert sha(oldrec)=='be4aa987f8d1c7bdf0c3b1999f89d1db3cb121c3fb138b6e6b470e6c19a69ac6'
expected=oldrec.read_text().replace('-native-save-plan-v2.json','-native-save-plan-v3.json').replace('91bd8877c64bba84c95d4b8a4209536ad82974dad220798726add1fd1c89deb2',sha(P)).replace('==112','==117').replace('112 exact stage paths','117 exact stage paths')
needle="for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path\n"
expected=expected.replace(needle,needle+"for path,h in p['preserved_v2_metadata_sha256'].items():assert sha(R/path)==h,path\n")
expected=expected.replace(" subprocess.run(['git','-c','core.whitespace=-blank-at-eol,-blank-at-eof','diff','--cached','--check'],cwd=R,check=True)"," # Keep raw logs byte-exact; check current source/registration whitespace explicitly.\n subprocess.run(['git','-c','core.whitespace=blank-at-eol,blank-at-eof,space-before-tab','diff','--cached','--check','--','rocq/SourceParallelWorkerTaskStore.v','rocq/SourceParallelStoredTaskEffects.v','rocq/verify.sh'],cwd=R,check=True)\n # _CoqProject retains its inherited blank final separator, with other whitespace still checked.\n subprocess.run(['git','-c','core.whitespace=blank-at-eol,space-before-tab','diff','--cached','--check','--','rocq/_CoqProject'],cwd=R,check=True)")
rec=Path(p['recorder']);assert rec.read_text()==expected;ast.parse(expected)
assert 'unrelated_hol_index_mismatches'not in p
assert p['global_index_provenance']['reconciliation_commit_reported_by_root']=='0006ea34108e3151c2eb45477c2f8c851f303dce'
assert p['global_index_provenance']['root_current_latest_source_sha256_entries_checked']==13204 and p['global_index_provenance']['root_current_mismatches']==0
oldplan=L/(S+'-native-save-plan-v2.json');assert sha(oldplan)=='91bd8877c64bba84c95d4b8a4209536ad82974dad220798726add1fd1c89deb2'
assert p['outputs']==load(oldplan)['outputs'] and p['baseline_shared_sha256']==load(oldplan)['baseline_shared_sha256']
for path in ['rocq/SourceParallelWorkerTaskStore.v','rocq/SourceParallelStoredTaskEffects.v']:
 text=(R/path).read_text();assert all(line==line.rstrip(' \t')for line in text.splitlines())and not text.endswith('\n\n')
for path in ['rocq/verify.sh','rocq/_CoqProject']:
 text=Path(p['outputs'][path]['candidate']).read_text();assert all(line==line.rstrip(' \t')for line in text.splitlines())
assert not Path(p['outputs']['rocq/verify.sh']['candidate']).read_text().endswith('\n\n')
assert (R/'rocq/_CoqProject').read_text().endswith('\n\n')and Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text().endswith('\n\n')
result={'status':'main4422_host_only_acceptance_and_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(rec),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_outputs':{path:row['sha256']for path,row in p['outputs'].items()},'exact_stage_paths':117,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'prior_pairs':4420,'new_pairs':2,'all_pairs':4422,'source_registration_inputs':4424,'libraries':703,'native_artifacts':3705,'kernel_seconds':22.63,'kernel_peak_rss_kib':3738320,'kernel_minimum_memory_free_percentage':81,'kernel_all_four_categories_empty':True,'exact_v2_recorder_metadata_and_whitespace_derivative':True,'candidate_outputs_byte_identical_to_v2':True,'root_reported_current_global_index_entries':13204,'root_reported_current_global_index_mismatches':0,'raw_logs_byte_exact_source_registration_whitespace_checked':True,'RESULTS_only_declared_fields_changed':True,'other_x64_HOL_status_preserved':True,'unrelated_global_index_match_claim':False,'prior_failed_versions_preserved':True,'noMark_true_and_native_limits_explicit':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recording_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
