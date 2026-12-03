"""Read-only Main4432 scoped acceptance candidates; no recorder or proof execution."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-selected-record-call'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/(S+'-native-save-plan-v1.json');assert sha(P)=='e3fd25bdeebf231fd2c5ad4ba609bdb8723f4dc163a6d321b3bf245a42b4fe91';p=load(P)
for path,h in p['baseline_shared_sha256'].items():assert sha(R/path)==h,path
for path,h in p['immutable_artifact_sha256'].items():assert sha(R/path)==h,path
for path,row in p['outputs'].items():assert sha(row['candidate'])==row['sha256'],path
for path in [p['checkpoint'],p['post_prepare_receipt'],p['stage_file']]:assert not(R/path).exists()
assert len(p['exact_stage_paths'])==len(set(p['exact_stage_paths']))==p['stage_path_count']==69
assert not set(p['source_only_excluded'])&set(p['exact_stage_paths'])
assert p['expected_git_head_reported_by_root']=='ea5dfb88423ae10c9ae16079e5a98c4616e78236'
cp=load(p['outputs'][p['checkpoint']]['candidate']);priorpath=R/cp['prior_identity_check']['checkpoint'];prior=load(priorpath)
assert sha(priorpath)==cp['prior_identity_check']['checkpoint_sha256']=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d'
rawp=R/cp['native_raw_receipt'];assert sha(rawp)==cp['native_raw_receipt_sha256']=='f2ea34aca01169c151a998454619f269c3a031a55140bf5638bb6952993f2401';raw=load(rawp)
assert cp['objects']=={**prior['objects'],**raw['new_objects']} and cp['module_count']==len(cp['objects'])==4432 and len(prior['objects'])==4430
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty'] and not raw['resource_stop'] and raw['monitor_error'] is None
assert cp['assumption_categories']=='all four empty' and cp['fully_recursive_audited_module_count']==3299 and cp['final_recursive_audit_required'] and cp['full_port_complete'] is False
assert(cp['previous_source_object_pairs_verified'],cp['unaffected_prior_objects_preserved'])==(4430,4430)
assert(raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(cp['kernel_seconds'],cp['peak_rss_kib'],cp['kernel_minimum_system_memory_free_percentage'])==(19.54,2930560,82)
assert cp['kernel_helper_terminal_status_reported_by_root']=={'session':28984,'exit_code':0,'reaped':True}
log=R/cp['kernel_log'];assert sha(log)==cp['kernel_log_sha256']==raw['kernel_log_sha256']=='e3b2d4ef336d500108061a59d7156ce62921684d8e34feecb7e81a00bc1210a2'
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',log.read_text())
assert 'MAIN4432_KERNEL_AUDIT exit=0 seconds=19.54 peakKiB=2930560' in log.read_text() and not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',log.read_text())
ap=R/cp['native_audit_proposal'];assert sha(ap)==cp['native_audit_proposal_sha256']==raw['proposal_sha256']=='d501884be537b3122cf854f21e9bb44d7d76047558428313d88a7f8332ebf44c';audit=load(ap)
assert cp['native_guards']==raw['guards']==audit['guards']=={'seconds':600,'rss_kib':12582912,'host_memory_free_percentage_floor':20,'sampling_seconds':0.5}
assert cp['kernel_command']==raw['command']==audit['command'] and raw['environment']==audit['native_environment'] and raw['environment']['OCAMLRUNPARAM']=='o=20'
assert cp['installed_library_inventory']==prior['installed_library_inventory']
assert cp['successful_firstcheck_evidence']==audit['firstcheck_records'] and cp['compile_evidence_kind']==audit['firstcheck_evidence_kind']
assert cp['compile_seconds']==23.15 and cp['compile_peak_rss_kib']==9044416
assert cp['files']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in raw['new_objects'].items()},**p['proposed_registration_sha256']}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
assert cp['scope']==p['scope'] and cp['historical_source_status_correction']==p['historical_status_correction']
for phrase in ['constructed successful-flush erasure witness, not a derived full driver trace','Actual outer worker/Main PCs','ControlledWait','Native reference/task/shared-object identity','noMark=true','separation','Ready packet producer']:
 assert phrase in cp['scope'],phrase
for phrase in ['Attempts1 and2 failed ordinarily','eight Selected.Step applications','changed only the invoked_kind and foreign_action','SelectedRecordCall is byte-identical','attempts4 through6 were not run','Earlier failures were not relabeled','No project-wide guard was lowered']:
 assert phrase in cp['historical_source_status_correction'],phrase
assert 'local_build_terminal_distinction' not in cp
assert cp['explicit_remaining_boundaries']==audit['explicit_remaining_boundaries']
readback=subprocess.run(audit['review_invocation'],capture_output=True,text=True,check=True)
assert readback.stdout=='MAIN4432_METADATA_ONLY_PASS:4430 exact prior pairs+2 preserved local-pass pairs;703 libraries;3705 runtime; no compiler or checker launched\n' and not readback.stderr
mods=audit['new_modules'];sp=load(R/audit['source_plan']);base=load(sp['statement_baseline_binding']);first=load(sp['original_binding'])
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='d133aaa250c19918c388af1952c509a55f30c23dd10d504f97c110a9e35a6497'
assert sha(L/(S+'-root-continuation-review-v2.json'))==sha(L/(S+'-continuation-review-v2.json'))=='a1c23d1e22b86419c19caa36c40b27550c09504973731a57ec5a1b585dac1183'
# Reuse only pure parser functions from the independently reviewed preaudit source.
preaudit=L/(S+'-native-preaudit-review-v1.py');assert sha(preaudit)=='1b33ebb590c158f872f35bf6176d22e7edb8dd80e4fcc9c7a4d9cea69e72aa62'
tree=ast.parse(preaudit.read_text());pure=ast.Module(body=[node for node in tree.body if isinstance(node,ast.FunctionDef)and node.name in ['mask','bodies','skeleton']],type_ignores=[]);ns={'re':re};exec(compile(pure,str(preaudit),'exec'),ns)
correction=base['correction'];assert correction['occurrences']==8
assert first['sources'][mods[1]]['source_text'].replace(correction['old_application'],correction['correct_application'])==base['sources'][mods[1]]['source_text']
for name in mods:
 final=sp['sources'][name]['source_text'];before=base['sources'][name]['source_text']
 assert ns['skeleton'](before)==ns['skeleton'](final)
 changes=[i+1 for i,(a,b)in enumerate(zip(ns['bodies'](before),ns['bodies'](final)))if a[1]!=b[1]]
 assert changes==([3,4]if name==mods[0]else[])
 assert(R/'rocq'/(name+'.v')).read_text()==final and hashlib.sha256(final.encode()).hexdigest()==raw['new_objects'][name]['source_sha256']
for attempt in [1,2,3]:
 f=load(L/(S+f'-firstcheck-attempt{attempt}-checkpoint.json'));assert f['helper_exited_and_reaped']and f['helper_exit_code']==(0 if attempt==3 else 1)
 text=(L/(S+f'-firstcheck-attempt{attempt}.log')).read_text();assert 'RESOURCE STOP'not in text and 'MONITOR ERROR'not in text
 assert f['passed_modules']==(mods if attempt==3 else[])
 for path,h in f.get('source_snapshots',{}).items():assert sha(path)==h
 if attempt==3:
  assert f['outputs']=={name:{'.v':pair['source_sha256'],'.vo':pair['object_sha256']}for name,pair in raw['new_objects'].items()}
  for number,row in f['prior_attempts'].items():assert row['receipt']==str(L/(S+f'-firstcheck-attempt{number}-checkpoint.json'))and sha(row['receipt'])==row['receipt_sha256']
old=load(R/'verification/RESULTS.json');new=load(p['outputs']['verification/RESULTS.json']['candidate'])
assert old['full_port_complete'] is False and new['full_port_complete'] is False and set(old)==set(new)
allowed={'recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries'}
for key in old:
 if key not in allowed:assert old[key]==new[key],key
assert{k:v for k,v in new['latest_checks'].items() if k!='rocq_parallel_selected_record_call'}==old['latest_checks']
assert{k:v for k,v in new['current_checked_boundaries'].items() if k!='rocq_main'}=={k:v for k,v in old['current_checked_boundaries'].items() if k!='rocq_main'}
assert new['current_checked_boundaries']['rocq_main']==p['checkpoint'].removeprefix('verification/')
assert new['latest_rocq_source_sha256']=={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**p['proposed_registration_sha256']} and len(new['latest_rocq_source_sha256'])==4434
updated={**new['latest_rocq_source_sha256'],**p['immutable_artifact_sha256'],p['checkpoint']:p['checkpoint_candidate_sha256']}
assert new['latest_source_sha256']=={**old['latest_source_sha256'],**updated}
status=(R/'verification/STATUS.md').read_text();change=p['status_replacement'];assert status.count(change['old_computed_paragraph'])==1
assert Path(p['outputs']['verification/STATUS.md']['candidate']).read_text()==status.replace(change['old_computed_paragraph'],change['new_computed_paragraph'],1)+change['appended_paragraph']
s=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourcePromiseSelectedRecordInstructions.v\n';assert s.count(needle)==1
s=s.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods));needle='  ConLeche.SourcePromiseSelectedRecordInstructions\n';assert s.count(needle)==1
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
oldrec=R/p['accepted_recorder_template'];assert sha(oldrec)==p['accepted_recorder_template_sha256']=='745f993ade1dfcb8956a73d5b8fb81dfb068e0a1d19e365bdeeefeba0d4bc599'
expected=oldrec.read_text().replace('rocq-parallel-concrete-record',S).replace('015223003f7bf17937110ed5136b6facce5e3041adfa307be181cd8e26fabdf2',sha(P))
expected=expected.replace('4432','__INPUTS__').replace('4430','4432').replace('__INPUTS__','4434').replace('==79','==69')
expected=expected.replace('SourcePromiseConcreteRecordStep','SourcePromiseRecordReplyShape').replace('SourcePromiseSelectedRecordInstructions','SourcePromiseSelectedRecordCall').replace('Check concrete record updates and stored record instructions','Check typed replies and selected record calls')
rec=Path(p['recorder']);assert rec.read_text()==expected;ast.parse(expected)
assert 'unrelated_hol_index_mismatches' not in p and 'no unrelated global mismatch or repair claimed' in p['global_index_scope']
result={'status':'main4432_host_only_acceptance_save_candidates_read_only_passed','plan_sha256':sha(P),'recorder_sha256':sha(rec),'reviewer_sha256':sha(__file__),'checkpoint_candidate_sha256':p['checkpoint_candidate_sha256'],'raw_audit_receipt_sha256':sha(rawp),'baseline_shared_sha256':p['baseline_shared_sha256'],'candidate_outputs':{path:row['sha256'] for path,row in p['outputs'].items()},'exact_stage_paths':69,'immutable_artifact_paths':len(p['immutable_artifact_sha256']),'prior_pairs':4430,'new_pairs':2,'all_pairs':4432,'source_registration_inputs':4434,'libraries':703,'native_artifacts':3705,'kernel_seconds':19.54,'kernel_peak_rss_kib':2930560,'kernel_minimum_memory_free_percentage':82,'kernel_all_four_categories_empty':True,'exact_accepted_recorder_derivative_with_dynamic_stage_count_print':True,'section_parameters_then_two_proof_body_repairs_distinct':True,'both_targets_passed_attempt3_all_three_attempts_preserved':True,'raw_logs_byte_exact_source_registration_whitespace_checked':True,'RESULTS_only_declared_fields_changed':True,'other_x64_HOL_status_preserved':True,'unrelated_global_index_match_claim':False,'global_PC_native_marking_and_termination_gaps_explicit':True,'future_mixed_driver_work_excluded':True,'full_port_complete':False,'final_recursive_audit_required':True,'fully_recursive_audited_module_count':3299,'no_recording_Git_compiler_kernel_Docker_or_parent_action':True}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
