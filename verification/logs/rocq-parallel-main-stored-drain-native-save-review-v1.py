"""Read-only Main4424 acceptance candidates; no recorder, Git, compiler or kernel invocation."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-main-stored-drain'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='833ecc8de1414ccea3eb755a4e389298b2dfa77e04d0e286955c450299ecb694';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
assert not (R/p['checkpoint']).exists() and not (R/p['post_prepare_receipt']).exists() and not (R/p['stage_file']).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==62
assert p['expected_git_head_reported_by_root']=='f281d2cbace2a1fb9a81a6c3fe8b9bd9956154ab'
cp=load(p['outputs'][p['checkpoint']]['candidate']);priorpath=R/cp['prior_identity_check']['checkpoint'];prior=load(priorpath)
assert sha(priorpath)==cp['prior_identity_check']['checkpoint_sha256']=='6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a'
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='c4d14437a5237fa5e47069fc259b4f7ab2dd29253741064f8e8a7d8f7cf6ec67';raw=load(rawp)
assert cp['objects']=={**prior['objects'],**raw['new_objects']} and cp['module_count']==len(cp['objects'])==4424 and len(prior['objects'])==4422
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty'] and not raw['resource_stop'] and raw['monitor_error'] is None
assert cp['assumption_categories']=='all four empty' and cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required'] and cp['full_port_complete'] is False
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(cp['kernel_seconds'],cp['peak_rss_kib'],cp['kernel_minimum_system_memory_free_percentage'])==(23.67,3832112,82)
assert cp['kernel_helper_terminal_status_reported_by_root']=={'session':8565,'exit_code':0,'reaped':True}
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4424_KERNEL_AUDIT exit=0 seconds=23.67 peakKiB=3832112' in log.read_text() and not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
ap=R/cp['native_audit_proposal'];assert sha(ap)==cp['native_audit_proposal_sha256']==raw['proposal_sha256'];audit=load(ap)
assert cp['native_guards']==raw['guards']==audit['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert cp['kernel_command']==raw['command']==audit['command'] and raw['environment']==audit['native_environment']
assert cp['installed_library_inventory']==prior['installed_library_inventory']
assert cp['successful_firstcheck_evidence']==audit['firstcheck_records'] and cp['compile_evidence_kind']==audit['firstcheck_evidence_kind']
assert cp['compile_seconds']==18.53 and cp['compile_peak_rss_kib']==12006464
assert cp['files']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in raw['new_objects'].items()},**p['proposed_registration_sha256']}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['scope']==p['scope'] and cp['historical_source_status_correction']==p['historical_status_correction']
for phrase in ['constructed successful-flush erasure witness, not a derived full driver trace','taskBefore','Native reference/task/shared-object identity','noMark=true']:
 assert phrase in cp['scope'],phrase
assert 'ReadOnlyValue passed attempt2' in cp['historical_source_status_correction'] and 'Main passed attempt3' in cp['historical_source_status_correction']
assert cp['explicit_remaining_boundaries']==audit['explicit_remaining_boundaries']
# The accepted audit helper's review-only branch precedes every compiler/checker launch.
readback=subprocess.run(audit['review_invocation'],capture_output=True,text=True,check=True)
assert readback.stdout=='MAIN4424_METADATA_ONLY_PASS:4422 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n' and not readback.stderr
# Every attempt and original source remains immutable. Only two local proof arguments and one import changed.
original=load(L/(S+'-source-proposal-v1.json'))
for m,row in original['sources'].items():
 originaltext=row['source_text'];assert hashlib.sha256(originaltext.encode()).hexdigest()==row['sha256']
 if m=='SourceTypedRefReadOnlyValue':
  expected=originaltext.replace('eapply W.invoked;[exact Safe|exact I|exact Invoke]', 'eapply (W.invoked V R None who H.Get s out);[exact Safe|exact I|exact Invoke]',1)
  expected=expected.replace('eapply W.invoked;[exact Safe|exact I|exact Invoke]', 'eapply (W.invoked V R None who H.Get s mid);[exact Safe|exact I|exact Invoke]',1)
 else:
  expected=originaltext.replace('From Stdlib Require Import Lists.List.\n','From Stdlib Require Import Lists.List.\nFrom Stdlib Require Import Arith.PeanoNat.\n',1)
 assert (R/'rocq'/(m+'.v')).read_text()==expected,m
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped'] and f['helper_exit_code']==(0 if attempt==3 else 1)
 assert (L/(S+f'-firstcheck-attempt{attempt}.log')).exists()
# Shared files are changed only in the exact additive fields and registered source order.
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate'])
assert old['full_port_complete'] is False and new['full_port_complete'] is False and set(old)==set(new)
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert {k:v for k,v in new['latest_checks'].items() if k!='rocq_parallel_main_stored_drain'}==old['latest_checks']
assert {k:v for k,v in new['current_checked_boundaries'].items() if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items() if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**p['proposed_registration_sha256']} and len(new['latest_rocq_source_sha256'])==4426
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']}
assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
status=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert status.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==status.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
mods=audit['new_modules'];s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelStoredTaskEffects.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods));needle='  ConLeche.SourceParallelStoredTaskEffects\n';assert s.count(needle)==1
s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
assert Path(p['outputs']['rocq/verify.sh']['candidate']).read_text()==s
assert Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text()==(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n'
for path,h in p['original_registration_sha256'].items():assert sha(R/path)==h==prior['files'][path]
for path,h in p['proposed_registration_sha256'].items():assert p['outputs'][path]['sha256']==h
# Entire recorder is an exact scoped derivative of accepted4422, not a new save protocol.
oldrec=R/p['accepted_recorder_template'];assert sha(oldrec)==p['accepted_recorder_template_sha256']=='13458e73af767132f5453aa212aa8d39fc88e417407917271b466731a6174662'
expected=oldrec.read_text().replace('rocq-parallel-worker-task-storage',S).replace('-native-save-plan-v3.json','-native-save-plan-v1.json').replace('abdfcb8c305b1f223de2d0a32072dc39f6c894c833014fb89123f220a67003b8',sha(P))
expected=expected.replace('4424','__NEW_INPUTS__').replace('4422','4424').replace('__NEW_INPUTS__','4426')
expected=expected.replace("for path,h in p['preserved_v2_metadata_sha256'].items():assert sha(R/path)==h,path\n",'').replace('==117','==62').replace('117 exact stage paths','62 exact stage paths')
expected=expected.replace('SourceParallelWorkerTaskStore','SourceTypedRefReadOnlyValue').replace('SourceParallelStoredTaskEffects','SourceParallelMainStoredDrain').replace('Check source worker completion and stored task observations','Check typed Main drain registration and stored task replies')
rec=Path(p['recorder']);assert rec.read_text()==expected;ast.parse(expected)
assert 'unrelated_hol_index_mismatches' not in p and 'no unrelated global mismatch or repair claimed' in p['global_index_scope']
for m in mods:
 text=(R/'rocq'/(m+'.v')).read_text();assert all(line==line.rstrip(' \t') for line in text.splitlines()) and not text.endswith('\n\n')
for path in ['rocq/verify.sh','rocq/_CoqProject']:
 text=Path(p['outputs'][path]['candidate']).read_text();assert all(line==line.rstrip(' \t') for line in text.splitlines())
assert not Path(p['outputs']['rocq/verify.sh']['candidate']).read_text().endswith('\n\n')
assert (R/'rocq/_CoqProject').read_text().endswith('\n\n') and Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text().endswith('\n\n')
assert all('spawn-task-state' not in path and 'SourceParallelSpawnTaskState' not in path for path in p['exact_stage_paths'])
result={'status':'main4424_host_only_acceptance_and_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(rec),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_outputs':{path:row['sha256'] for path,row in p['outputs'].items()},'exact_stage_paths':62,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'prior_pairs':4422,'new_pairs':2,'all_pairs':4424,'source_registration_inputs':4426,'libraries':703,'native_artifacts':3705,'kernel_seconds':23.67,'kernel_peak_rss_kib':3832112,'kernel_minimum_memory_free_percentage':82,'kernel_all_four_categories_empty':True,'exact_accepted_recorder_derivative':True,'exact_two_proof_arguments_and_singleton_import_only':True,'all_three_attempts_and_original_sources_preserved':True,'raw_logs_byte_exact_source_registration_whitespace_checked':True,'RESULTS_only_declared_fields_changed':True,'other_x64_HOL_status_preserved':True,'unrelated_global_index_match_claim':False,'constructed_Main_witness_and_remaining_driver_native_limits_explicit':True,'uncompiled_joint_source_excluded':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recording_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
