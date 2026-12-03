"""Read-only Main4430 scoped acceptance candidates; no recorder or proof execution."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-concrete-record'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='015223003f7bf17937110ed5136b6facce5e3041adfa307be181cd8e26fabdf2';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
for path in [p['checkpoint'],p['post_prepare_receipt'],p['stage_file']]:assert not(R/path).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==79
assert not set(p['source_only_excluded'])&set(p['exact_stage_paths'])
assert p['expected_git_head_reported_by_root']=='d6a95bfe1becf75fb16034025f6dcf14f25e2c93'
cp=load(p['outputs'][p['checkpoint']]['candidate']);priorpath=R/cp['prior_identity_check']['checkpoint'];prior=load(priorpath)
assert sha(priorpath)==cp['prior_identity_check']['checkpoint_sha256']=='feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4'
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='a8e313558e083bac039bee4d6197d122ad523615ce79804efe40aa2059e91638';raw=load(rawp)
assert cp['objects']=={**prior['objects'],**raw['new_objects']} and cp['module_count']==len(cp['objects'])==4430 and len(prior['objects'])==4428
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty'] and not raw['resource_stop'] and raw['monitor_error'] is None
assert cp['assumption_categories']=='all four empty' and cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required'] and cp['full_port_complete'] is False
assert(cp['previous_source_object_pairs_verified'],cp['unaffected_prior_objects_preserved'])==(4428,4428)
assert(raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(cp['kernel_seconds'],cp['peak_rss_kib'],cp['kernel_minimum_system_memory_free_percentage'])==(16.99,2398288,82)
assert cp['kernel_helper_terminal_status_reported_by_root']=={'session':75747,'exit_code':0,'reaped':True}
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']=='c7928a7cbca2ae48652cf7c06b814ab1384886c7c1161c4d0fd9fd31c8a2ad39'
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4430_KERNEL_AUDIT exit=0 seconds=16.99 peakKiB=2398288' in log.read_text() and not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
ap=R/cp['native_audit_proposal'];assert sha(ap)==cp['native_audit_proposal_sha256']==raw['proposal_sha256']=='95d41e5d71bffc16c9234dda2468b1d114bc0c110c1c9a5217b6205dac1e7f9b';audit=load(ap)
assert cp['native_guards']==raw['guards']==audit['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert cp['kernel_command']==raw['command']==audit['command'] and raw['environment']==audit['native_environment'] and raw['environment']['OCAMLRUNPARAM']=='o=20'
assert cp['installed_library_inventory']==prior['installed_library_inventory']
assert cp['successful_firstcheck_evidence']==audit['firstcheck_records'] and cp['compile_evidence_kind']==audit['firstcheck_evidence_kind']
assert cp['compile_seconds']==19.54 and cp['compile_peak_rss_kib']==6935392
assert cp['files']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in raw['new_objects'].items()},**p['proposed_registration_sha256']}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['scope']==p['scope'] and cp['historical_source_status_correction']==p['historical_status_correction']
for phrase in ['constructed successful-flush erasure witness, not a derived full driver trace','actual outer worker/Main PCs','ControlledWait','Native reference/task/shared-object identity','noMark=true','separation','Ready phase producer']:
 assert phrase in cp['scope'],phrase
for phrase in ['Attempt1 failed ordinarily','15 local module aliases','10 proof-local apply-to-eapply repairs','Attempt3 added only explicit','reusing Concrete without rebuilding','Earlier failures were not relabeled','not constitute an isolated memory benchmark']:
 assert phrase in cp['historical_source_status_correction'],phrase
assert 'local_build_terminal_distinction' not in cp
assert cp['explicit_remaining_boundaries']==audit['explicit_remaining_boundaries']
readback=subprocess.run(audit['review_invocation'],capture_output=True,text=True,check=True)
assert readback.stdout=='MAIN4430_METADATA_ONLY_PASS:4428 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n' and not readback.stderr
mods=audit['new_modules'];sp=load(R/audit['source_plan']);qualified=load(sp['qualified_binding'])
assert sha(sp['root_qualification_review'])==sp['root_qualification_review_sha256']=='717a680f50bd72004ad2022b15c8022b34e7d29f1bee45dfa61549f3b7d3c465'
assert sha(L/(S+'-final-source-root-review-v1.json'))=='0106324093153d25ccf3f87041e4007744370f56fa518f1b47cee3f4edad7e19'
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='58302fd6aebddb8028d32336c3eebb76fef288bf5b9e82ae635f5161a3f0d844'
for name in mods:
 final=qualified['sources'][name]['source_text']
 if name==mods[1]:
  assert final.count('Definition put controls actor phase:=')==1
  final=final.replace('Definition put controls actor phase:=','Definition put(controls:nat->PC)(actor:nat)(phase:PC):=')
 assert(R/'rocq'/(name+'.v')).read_text()==sp['sources'][name]['source_text']==final
 assert hashlib.sha256(final.encode()).hexdigest()==raw['new_objects'][name]['source_sha256']
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped']and f['helper_exit_code']==(0 if attempt==3 else 1)
 text=(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text();assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 if attempt==1:assert f['passed_modules']==[]
 if attempt==2:assert f['passed_modules']==[mods[0]]
 if attempt==3:assert f['passed_modules']==[mods[1]]and f['retained_local_pairs_verified'][mods[0]]==raw['new_objects'][mods[0]]
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate'])
assert old['full_port_complete'] is False and new['full_port_complete'] is False and set(old)==set(new)
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert{k:v for k,v in new['latest_checks'].items() if k!='rocq_parallel_concrete_record'}==old['latest_checks']
assert{k:v for k,v in new['current_checked_boundaries'].items() if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items() if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**p['proposed_registration_sha256']} and len(new['latest_rocq_source_sha256'])==4432
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']}
assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
status=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert status.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==status.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelSignalWaitValue.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods));needle='  ConLeche.SourceParallelSignalWaitValue\n';assert s.count(needle)==1
s=s.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
assert Path(p['outputs']['rocq/verify.sh']['candidate']).read_text()==s
assert Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text()==(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n'
for path,h in p['original_registration_sha256'].items():assert sha(R/path)==h==prior['files'][path]
for path,h in p['proposed_registration_sha256'].items():assert p['outputs'][path]['sha256']==h
for m in mods:
 text=(R/'rocq'/(m+'.v')).read_text();assert all(line==line.rstrip(' \t') for line in text.splitlines()) and not text.endswith('\n\n')
for path in ['rocq/verify.sh','rocq/_CoqProject']:
 text=Path(p['outputs'][path]['candidate']).read_text();assert all(line==line.rstrip(' \t') for line in text.splitlines())
assert not Path(p['outputs']['rocq/verify.sh']['candidate']).read_text().endswith('\n\n')
assert(R/'rocq/_CoqProject').read_text().endswith('\n\n') and Path(p['outputs']['rocq/_CoqProject']['candidate']).read_text().endswith('\n\n')
oldrec=R/p['accepted_recorder_template'];assert sha(oldrec)==p['accepted_recorder_template_sha256']=='9bcdf495fe97d8ebe077e3676251f182a6089836a2052a198b57953e1ac97d2b'
expected=oldrec.read_text().replace('rocq-parallel-order-signal',S).replace('3460310acb9640c228747ba65a19dd371e304ed8b97295c21197237bbcbbac42',sha(P))
expected=expected.replace('4430','__INPUTS__').replace('4428','4430').replace('__INPUTS__','4432').replace('==69','==79')
expected=expected.replace('SourceParallelSpawnTaskOrder','SourcePromiseConcreteRecordStep').replace('SourceParallelSignalWaitValue','SourcePromiseSelectedRecordInstructions').replace('Check ordered spawn and logical signal wait invariants','Check concrete record updates and stored record instructions')
rec=Path(p['recorder']);assert rec.read_text()==expected;ast.parse(expected)
assert 'unrelated_hol_index_mismatches' not in p and 'no unrelated global mismatch or repair claimed' in p['global_index_scope']
result={'status':'main4430_host_only_acceptance_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(rec),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_outputs':{path:row['sha256'] for path,row in p['outputs'].items()},'exact_stage_paths':79,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'prior_pairs':4428,'new_pairs':2,'all_pairs':4430,'source_registration_inputs':4432,'libraries':703,'native_artifacts':3705,'kernel_seconds':16.99,'kernel_peak_rss_kib':2398288,'kernel_minimum_memory_free_percentage':82,'kernel_all_four_categories_empty':True,'exact_accepted_recorder_derivative_with_dynamic_stage_count_print':True,'mechanical_qualification_proof_repairs_and_put_types_distinct':True,'passed_Concrete_reused_all_three_attempts_preserved':True,'raw_logs_byte_exact_source_registration_whitespace_checked':True,'RESULTS_only_declared_fields_changed':True,'other_x64_HOL_status_preserved':True,'unrelated_global_index_match_claim':False,'global_PC_native_marking_and_termination_gaps_explicit':True,'uncompiled_reply_consumer_drafts_excluded':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recording_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
