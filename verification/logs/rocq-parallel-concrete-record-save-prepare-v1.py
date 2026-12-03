"""Prepare private Main4430 candidate bytes only; no shared registration or Git action."""
from pathlib import Path
import copy,datetime,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native'
S='rocq-parallel-concrete-record';D=N/'main4430-save-candidate-v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def write(p,text):
 assert not p.exists(),p
 p.write_text(text)
def put(p,obj):write(p,json.dumps(obj,indent=2)+'\n')
P=L/(S+'-native-audit-proposal-v1.json');p=load(P);rawp=Path(p['audit_receipt']);raw=load(rawp)
C=R/p['prior_checkpoint'];prior=load(C)
assert sha(P)=='95d41e5d71bffc16c9234dda2468b1d114bc0c110c1c9a5217b6205dac1e7f9b'
assert sha(rawp)=='a8e313558e083bac039bee4d6197d122ad523615ce79804efe40aa2059e91638'
assert sha(C)==p['prior_checkpoint_sha256']=='feee47d96636b66f334517595776c7ad62563f987f697a40f5599a7322942ea4'
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert not raw['resource_stop'] and raw['monitor_error'] is None
assert raw['new_objects']==p['new_objects']==load(p['audited_objects_output'])
assert raw['command']==p['command'] and raw['environment']==p['native_environment'] and raw['guards']==p['guards']
assert raw['proposal_sha256']==sha(P) and raw['helper_sha256']==p['helper_sha256']
log=R/raw['kernel_log'];assert sha(log)==raw['kernel_log_sha256']=='c7928a7cbca2ae48652cf7c06b814ab1384886c7c1161c4d0fd9fd31c8a2ad39'
text=log.read_text()
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',text)
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',text)
assert 'MAIN4430_KERNEL_AUDIT exit=0 seconds=16.99 peakKiB=2398288' in text
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(16.99,2398288,82)
for name in [S+'-root-prebuild-review-v1.json',S+'-root-prebuild-review-v2.json',S+'-native-root-preaudit-review-v1.json',S+'-final-source-root-review-v1.json',S+'-root-source-review-v1.json']:
 src=Path('/tmp')/name;dst=L/name;assert src.exists() and not dst.exists()
 shutil.copyfile(src,dst)
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='58302fd6aebddb8028d32336c3eebb76fef288bf5b9e82ae635f5161a3f0d844'
assert not D.exists();D.mkdir()
mods=p['new_modules'];baseline={path:sha(R/path) for path in ['verification/RESULTS.json','verification/STATUS.md','rocq/verify.sh','rocq/_CoqProject']}
for path in ['rocq/verify.sh','rocq/_CoqProject']:assert baseline[path]==prior['files'][path]
reg=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelSignalWaitValue.v\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods))
needle='  ConLeche.SourceParallelSignalWaitValue\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
write(D/'verify.sh',reg)
write(D/'_CoqProject',(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n')
regpins={'rocq/verify.sh':sha(D/'verify.sh'),'rocq/_CoqProject':sha(D/'_CoqProject')}
scope=('Two new source modules compute actual record-reference and release-frame updates, deriving the old AmbientExecution and output-record equality premises; stored actor record PCs select each invocation, tick and return. '
 'Publication selects its packet from the same shared worker Ready phase. The resulting caller and foreign-step/frame facts are conclusions, not ambient/output callbacks. '
 'The two targets passed independent native kernel checking with exact reuse of 4,428 audited dependency pairs, yielding a 4,430-module cumulative target-checked main boundary; all four assumption categories are empty. '
 'Their record PCs still need entry and return composition with actual outer worker/Main PCs. The Ready phase producer, complete commit/wait/cleanup driver, initialization and missing-record branches remain open. '
 'The prior Main.finish remains a constructed successful-flush erasure witness, not a derived full driver trace. A logical frame or justified macro-step compression for ControlledWait is still required. '
 'Native reference/task/shared-object identity, actor-to-thread correspondence and separation, marked installation, IO errors, fairness and termination remain separate obligations; existing installed steps retain noMark=true. '
 'Full-port completion and the final recursive audit remain open.')
historical=('Immutable creation-time uncompiled/pending labels are historical. Attempt1 failed ordinarily at apply inference before completing Concrete. Its 15 local module aliases were mechanically eliminated by full qualification, with 10 proof-local apply-to-eapply repairs. '
 'Attempt2 completed Concrete and then failed on the untyped Selected put binder. Attempt3 added only explicit controls:nat->PC, actor:nat and phase:PC annotations and passed Selected, reusing Concrete without rebuilding. '
 'The full qualifier mapping, root source reviews, failed source versions and all three actual exit/reap records are preserved. No premise or import was added. Earlier failures were not relabeled. '
 'Concrete measured 57.11 seconds/7,101,568 KiB before the earlier proof failure versus 9.76 seconds/6,922,992 KiB for the completed qualified proof. These different completion points and accompanying tactic repairs do not constitute an isolated memory benchmark or justify lower project-wide guards. '
 'The independent kernel subsequently checked both final pairs under the original audit limits.')
paths={**p['evidence_files'],**{str(q.relative_to(R)):sha(q) for q in sorted(L.glob(S+'-*')) if q.is_file()}}
for m,row in p['new_objects'].items():paths['rocq/'+m+'.v']=row['source_sha256']
cp=copy.deepcopy(prior)
cp.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='Passed kernel audit of every new target with exact audited dependency reuse',audit_kind='target-only with audited dependency reuse',module_count=4430,new_modules=mods,changed_prior_modules=[],files={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in p['new_objects'].items()},**regpins},kernel_log=raw['kernel_log'],kernel_log_sha256=sha(log),compile_logs={m:{'log':str(Path(row['log']).relative_to(R)),'sha256':row['log_sha256']} for m,row in p['firstcheck_records'].items()},compile_seconds=round(sum(x['module_seconds'] for x in p['firstcheck_records'].values()),2),compile_peak_rss_kib=max(x['module_peak_rss_kib'] for x in p['firstcheck_records'].values()),kernel_seconds=raw['seconds'],peak_rss_kib=raw['peak_rss_kib'],kernel_minimum_system_memory_free_percentage=raw['minimum_host_memory_free_percentage'],scope=scope,explicit_remaining_boundaries=p['explicit_remaining_boundaries'],historical_source_status_correction=historical,previous_source_object_pairs_verified=4428,prior_identity_check={'checkpoint':p['prior_checkpoint'],'checkpoint_sha256':p['prior_checkpoint_sha256'],'saved_commit_reported_by_root':'76766ab6c0bf1ed76b750d02889bd82f915ffb58','Git_read_not_performed':True},unaffected_prior_objects_preserved=4428,compile_evidence_kind=p['firstcheck_evidence_kind'],successful_firstcheck_evidence=p['firstcheck_records'],native_audit_proposal=str(P.relative_to(R)),native_audit_proposal_sha256=sha(P),native_raw_receipt=str(rawp.relative_to(R)),native_raw_receipt_sha256=sha(rawp),kernel_command=raw['command'],native_guards=raw['guards'],kernel_checker_exited_and_reaped=True,kernel_helper_terminal_status_reported_by_root={'session':75747,'exit_code':0,'reaped':True},objects={**prior['objects'],**p['new_objects']},full_port_complete=False,fully_recursive_audited_module_count=3299,final_recursive_audit_required=True)
cp.pop('local_build_terminal_distinction',None) # Its original 4428 record remains immutable in the prior checkpoint.
assert len(cp['objects'])==4430
cp['controlled_local_build_evidence']={path:h for path,h in paths.items() if any(x in path for x in ['attempt1','attempt2','attempt3','source-proposal-v','-source-binding-','qualification','-source-diff-'])}
cp['transcription_files']={**prior.get('transcription_files',{}),**{path:h for path,h in paths.items() if path.startswith('verification/')}}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
canonical='verification/logs/'+S+'-closure-checkpoint.json';assert not (R/canonical).exists();put(D/'closure-checkpoint.json',cp)
old=load(R/'verification/RESULTS.json');results=copy.deepcopy(old)
assert old['full_port_complete'] is False and old['current_checked_boundaries']['rocq_main']==p['prior_checkpoint'].removeprefix('verification/')
frozen={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**regpins};assert len(frozen)==4432
for path,h in old['latest_rocq_source_sha256'].items():
 if path not in regpins:assert frozen[path]==h,path
results['recorded_utc']=cp['recorded_utc'];results['latest_rocq_source_sha256']=frozen
results['latest_source_sha256'].update({**frozen,**paths,canonical:sha(D/'closure-checkpoint.json')})
key='rocq_parallel_concrete_record';assert key not in results['latest_checks']
results['latest_checks'][key]={'command':'Reuse 4,428 exact audited dependency pairs and703 copied libraries; independently check Concrete and Selected local-pass pairs. Concrete passed attempt2 and was reused; Selected passed attempt3. Combined boundary 4,430 modules.','exit_code':0,'log':cp['kernel_log'].removeprefix('verification/'),'manifest':canonical.removeprefix('verification/'),'scope':scope,'historical_source_status_correction':historical}
results['current_checked_boundaries']['rocq_main']=canonical.removeprefix('verification/');put(D/'RESULTS.json',results)
status=(R/'verification/STATUS.md').read_text();start=status.index('Computed checking:');end=status.index('\n\n',start);oldparagraph=status[start:end]
newparagraph='Computed checking: '+scope+' Evidence: `'+canonical.removeprefix('verification/')+'`.'
append=('\nConcreteRecordStep and SelectedRecordInstructions passed independent native kernel checking in 16.99 seconds, peaking at 2,398,288 KiB RSS with at least 82% system free memory; all four assumption categories were empty. '
 'The cumulative main target boundary is 4,430 modules; the last full recursive audit remains 3,299 modules. All three local attempt records and original source versions are preserved.\n\n'+scope+' '+historical+' Evidence: `'+canonical.removeprefix('verification/')+'`.\n')
write(D/'STATUS.md',status[:start]+newparagraph+status[end:]+append)
outputs={canonical:{'candidate':str(D/'closure-checkpoint.json'),'sha256':sha(D/'closure-checkpoint.json')},'verification/RESULTS.json':{'candidate':str(D/'RESULTS.json'),'sha256':sha(D/'RESULTS.json')},'verification/STATUS.md':{'candidate':str(D/'STATUS.md'),'sha256':sha(D/'STATUS.md')},**{path:{'candidate':str(D/Path(path).name),'sha256':h} for path,h in regpins.items()}}
planpath=L/(S+'-native-save-plan-v1.json');rec=L/(S+'-native-record-v1.py');reviewer=L/(S+'-native-save-review-v1.py');proposal=L/(S+'-native-save-proposal-v1.json');report=L/(S+'-native-save-review-v1.json');commands=L/(S+'-native-save-commands-v1.json');applied='verification/logs/'+S+'-recording-applied-v1.json'
extra=[str(q.relative_to(R)) for q in [planpath,rec,reviewer,proposal,report,commands]]
stage=sorted(set(paths)|set(outputs)|set(extra)|{applied})
plan={'status':'frozen_host_only_main4430_additive_recording_proposal_unexecuted','expected_git_head_reported_by_root':'d6a95bfe1becf75fb16034025f6dcf14f25e2c93','head_read_performed':False,'baseline_shared_sha256':baseline,'immutable_artifact_sha256':paths,'outputs':outputs,'checkpoint':canonical,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'proposal':str(proposal),'recorder':str(rec),'reviewer':str(reviewer),'review_report':str(report),'commands':str(commands),'source_only_excluded':['rocq/SourcePromiseRecordReplyShape.v','rocq/SourcePromiseSelectedRecordCall.v','verification/logs/rocq-parallel-joint-driver-foreign-step-design-v1.json'],'exact_stage_paths':stage,'stage_path_count':len(stage),'stage_file':'verification/logs/.main4430-stage','post_prepare_receipt':applied,'scope':scope,'historical_status_correction':historical,'status_replacement':{'old_computed_paragraph':oldparagraph,'new_computed_paragraph':newparagraph,'appended_paragraph':append},'results_changes':['recorded_utc','latest_rocq_source_sha256 = 4,432 exact source/registration inputs','latest_source_sha256 additive own source/evidence','latest_checks.rocq_parallel_concrete_record','current_checked_boundaries.rocq_main only'],'global_index_scope':'Exact main closure and own staged candidates only; no unrelated global mismatch or repair claimed. Root previously verified zero mismatches after saved reconciliation.','original_registration_sha256':{k:baseline[k] for k in regpins},'proposed_registration_sha256':regpins,'accepted_recorder_template':'verification/logs/rocq-parallel-order-signal-native-record-v1.py','accepted_recorder_template_sha256':'9bcdf495fe97d8ebe077e3676251f182a6089836a2052a198b57953e1ac97d2b','no_Docker_parent_compiler_checker_Git_mutation_performed':True,'no_recorder_execution_or_shared_file_writes':True,'final_recursive_audit_required':True,'full_port_complete':False}
put(planpath,plan)
print(json.dumps({'plan_sha256':sha(planpath),'stage_paths':len(stage),'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'own_artifact_paths':len(paths),'shared_files_untouched':True},indent=2))
