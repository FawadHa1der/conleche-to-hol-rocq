"""Prepare private Main4432 candidate bytes only; no shared registration or Git action."""
from pathlib import Path
import copy,datetime,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native'
S='rocq-parallel-selected-record-call';D=N/'main4432-save-candidate-v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def write(p,text):
 assert not p.exists(),p
 p.write_text(text)
def put(p,obj):write(p,json.dumps(obj,indent=2)+'\n')
P=L/(S+'-native-audit-proposal-v1.json');p=load(P);rawp=Path(p['audit_receipt']);raw=load(rawp)
C=R/p['prior_checkpoint'];prior=load(C)
assert sha(P)=='d501884be537b3122cf854f21e9bb44d7d76047558428313d88a7f8332ebf44c'
assert sha(rawp)=='f2ea34aca01169c151a998454619f269c3a031a55140bf5638bb6952993f2401'
assert sha(C)==p['prior_checkpoint_sha256']=='82c6719b8426d9deab5699a48d2fef1d61a21447dea1d390d5868e773efa9d9d'
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert not raw['resource_stop'] and raw['monitor_error'] is None
assert raw['new_objects']==p['new_objects']==load(p['audited_objects_output'])
assert raw['command']==p['command'] and raw['environment']==p['native_environment'] and raw['guards']==p['guards']
assert raw['proposal_sha256']==sha(P) and raw['helper_sha256']==p['helper_sha256']
log=R/raw['kernel_log'];assert sha(log)==raw['kernel_log_sha256']=='e3b2d4ef336d500108061a59d7156ce62921684d8e34feecb7e81a00bc1210a2'
text=log.read_text()
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',text)
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',text)
assert 'MAIN4432_KERNEL_AUDIT exit=0 seconds=19.54 peakKiB=2930560' in text
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(19.54,2930560,82)
for name in [S+'-root-prebuild-review-v1.json',S+'-root-continuation-review-v2.json',S+'-native-root-preaudit-review-v1.json']:
 src=Path('/tmp')/name;dst=L/name;assert src.exists() and not dst.exists()
 shutil.copyfile(src,dst)
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='d133aaa250c19918c388af1952c509a55f30c23dd10d504f97c110a9e35a6497'
assert not D.exists();D.mkdir()
mods=p['new_modules'];baseline={path:sha(R/path) for path in ['verification/RESULTS.json','verification/STATUS.md','rocq/verify.sh','rocq/_CoqProject']}
for path in ['rocq/verify.sh','rocq/_CoqProject']:assert baseline[path]==prior['files'][path]
reg=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourcePromiseSelectedRecordInstructions.v\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods))
needle='  ConLeche.SourcePromiseSelectedRecordInstructions\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
write(D/'verify.sh',reg)
write(D/'_CoqProject',(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n')
regpins={'rocq/verify.sh':sha(D/'verify.sh'),'rocq/_CoqProject':sha(D/'_CoqProject')}
scope=('Two new source modules derive typed record replies from actual invocations and physical reference ticks, then derive the old typed RecordCall trace and decoded boolean from a finite selected-PC interval. '
 'No completed call, desired reply, ambient execution or output-record equality is an input to these new conclusions. The existing worker Claim follows for the exact scheduled lift of this record-only interval; this is not equality with an arbitrary mixed-driver physical endpoint. '
 'Both targets passed independent native kernel checking with exact reuse of 4,430 audited dependency pairs, yielding a 4,432-module cumulative target-checked main boundary; all four assumption categories are empty. '
 'Actual outer worker/Main PCs must still enter Invoke and consume Replied; initial controls, the Ready packet producer, full nextReady/commit/wait/cleanup and other driver branches remain open. '
 'A combined runtime with explicit stored actor PCs and an observational projection carrying noncaller fields is still required for mixed-driver traces. The old Claim theorem remains unchanged. '
 'The prior Main.finish remains a constructed successful-flush erasure witness, not a derived full driver trace. A logical frame or justified macro-step compression for ControlledWait is still required. '
 'Native reference/task/shared-object identity, actor-to-thread correspondence and separation, marked installation, IO errors, fairness and termination remain separate obligations; existing installed steps retain noMark=true. '
 'Full-port completion and the final recursive audit remain open.')
historical=('Immutable creation-time uncompiled/pending labels are historical. Source proposal v2 separately corrected eight Selected.Step applications to its actual retained Section parameters. '
 'Attempts1 and2 failed ordinarily in ReplyShape.invoked_kind, with no passed module; both exact source versions, raw logs and terminal/reap receipts remain preserved. '
 'Attempt3 changed only the invoked_kind and foreign_action Proof/Qed bodies to explicitly convertible nested option_map expressions and corresponding projected phase goals, aligning the direct invoke with legacy aliases. '
 'Definitions, imports and theorem statements are byte-identical to approved v2. SelectedRecordCall is byte-identical to approved v2 and all seven of its proofs passed without further changes. '
 'Both modules passed attempt3 under the original 300-second/12-GiB/20-percent/o=1 compiler guards; bounded attempts4 through6 were not run. Earlier failures were not relabeled. '
 'The independent kernel subsequently checked both final pairs under the original 600-second/12-GiB/20-percent/o=20 audit limits. No project-wide guard was lowered.')
paths={**p['evidence_files'],**{str(q.relative_to(R)):sha(q) for q in sorted(L.glob(S+'-*')) if q.is_file()}}
for m,row in p['new_objects'].items():paths['rocq/'+m+'.v']=row['source_sha256']
cp=copy.deepcopy(prior)
cp.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='Passed kernel audit of every new target with exact audited dependency reuse',audit_kind='target-only with audited dependency reuse',module_count=4432,new_modules=mods,changed_prior_modules=[],files={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in p['new_objects'].items()},**regpins},kernel_log=raw['kernel_log'],kernel_log_sha256=sha(log),compile_logs={m:{'log':str(Path(row['log']).relative_to(R)),'sha256':row['log_sha256']} for m,row in p['firstcheck_records'].items()},compile_seconds=round(sum(x['module_seconds'] for x in p['firstcheck_records'].values()),2),compile_peak_rss_kib=max(x['module_peak_rss_kib'] for x in p['firstcheck_records'].values()),kernel_seconds=raw['seconds'],peak_rss_kib=raw['peak_rss_kib'],kernel_minimum_system_memory_free_percentage=raw['minimum_host_memory_free_percentage'],scope=scope,explicit_remaining_boundaries=p['explicit_remaining_boundaries'],historical_source_status_correction=historical,previous_source_object_pairs_verified=4430,prior_identity_check={'checkpoint':p['prior_checkpoint'],'checkpoint_sha256':p['prior_checkpoint_sha256'],'saved_commit_reported_by_root':'adbb0635fd5d3b95f6eb56535b5c08d0dadb401b','Git_read_not_performed':True},unaffected_prior_objects_preserved=4430,compile_evidence_kind=p['firstcheck_evidence_kind'],successful_firstcheck_evidence=p['firstcheck_records'],native_audit_proposal=str(P.relative_to(R)),native_audit_proposal_sha256=sha(P),native_raw_receipt=str(rawp.relative_to(R)),native_raw_receipt_sha256=sha(rawp),kernel_command=raw['command'],native_guards=raw['guards'],kernel_checker_exited_and_reaped=True,kernel_helper_terminal_status_reported_by_root={'session':28984,'exit_code':0,'reaped':True},objects={**prior['objects'],**p['new_objects']},full_port_complete=False,fully_recursive_audited_module_count=3299,final_recursive_audit_required=True)
cp.pop('local_build_terminal_distinction',None) # Its original 4430 record remains immutable in the prior checkpoint.
assert len(cp['objects'])==4432
cp['controlled_local_build_evidence']={path:h for path,h in paths.items() if any(x in path for x in ['attempt1','attempt2','attempt3','source-proposal-v','-source-binding-','continuation','-source-diff-','-proof-only-diff-','section-parameters'])}
cp['transcription_files']={**prior.get('transcription_files',{}),**{path:h for path,h in paths.items() if path.startswith('verification/')}}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
canonical='verification/logs/'+S+'-closure-checkpoint.json';assert not (R/canonical).exists();put(D/'closure-checkpoint.json',cp)
old=load(R/'verification/RESULTS.json');results=copy.deepcopy(old)
assert old['full_port_complete'] is False and old['current_checked_boundaries']['rocq_main']==p['prior_checkpoint'].removeprefix('verification/')
frozen={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**regpins};assert len(frozen)==4434
for path,h in old['latest_rocq_source_sha256'].items():
 if path not in regpins:assert frozen[path]==h,path
results['recorded_utc']=cp['recorded_utc'];results['latest_rocq_source_sha256']=frozen
results['latest_source_sha256'].update({**frozen,**paths,canonical:sha(D/'closure-checkpoint.json')})
key='rocq_parallel_selected_record_call';assert key not in results['latest_checks']
results['latest_checks'][key]={'command':'Reuse 4,430 exact audited dependency pairs and703 copied libraries; independently check both typed-reply/RecordCall local-pass pairs from attempt3. Combined boundary 4,432 modules.','exit_code':0,'log':cp['kernel_log'].removeprefix('verification/'),'manifest':canonical.removeprefix('verification/'),'scope':scope,'historical_source_status_correction':historical}
results['current_checked_boundaries']['rocq_main']=canonical.removeprefix('verification/');put(D/'RESULTS.json',results)
status=(R/'verification/STATUS.md').read_text();start=status.index('Computed checking:');end=status.index('\n\n',start);oldparagraph=status[start:end]
newparagraph='Computed checking: '+scope+' Evidence: `'+canonical.removeprefix('verification/')+'`.'
append=('\nRecordReplyShape and SelectedRecordCall passed independent native kernel checking in 19.54 seconds, peaking at 2,930,560 KiB RSS with at least 82% system free memory; all four assumption categories were empty. '
 'The cumulative main target boundary is 4,432 modules; the last full recursive audit remains 3,299 modules. All three local attempt records and original source versions are preserved.\n\n'+scope+' '+historical+' Evidence: `'+canonical.removeprefix('verification/')+'`.\n')
write(D/'STATUS.md',status[:start]+newparagraph+status[end:]+append)
outputs={canonical:{'candidate':str(D/'closure-checkpoint.json'),'sha256':sha(D/'closure-checkpoint.json')},'verification/RESULTS.json':{'candidate':str(D/'RESULTS.json'),'sha256':sha(D/'RESULTS.json')},'verification/STATUS.md':{'candidate':str(D/'STATUS.md'),'sha256':sha(D/'STATUS.md')},**{path:{'candidate':str(D/Path(path).name),'sha256':h} for path,h in regpins.items()}}
planpath=L/(S+'-native-save-plan-v1.json');rec=L/(S+'-native-record-v1.py');reviewer=L/(S+'-native-save-review-v1.py');proposal=L/(S+'-native-save-proposal-v1.json');report=L/(S+'-native-save-review-v1.json');commands=L/(S+'-native-save-commands-v1.json');applied='verification/logs/'+S+'-recording-applied-v1.json'
extra=[str(q.relative_to(R)) for q in [planpath,rec,reviewer,proposal,report,commands]]
stage=sorted(set(paths)|set(outputs)|set(extra)|{applied})
plan={'status':'frozen_host_only_main4432_additive_recording_proposal_unexecuted','expected_git_head_reported_by_root':'ea5dfb88423ae10c9ae16079e5a98c4616e78236','head_read_performed':False,'baseline_shared_sha256':baseline,'immutable_artifact_sha256':paths,'outputs':outputs,'checkpoint':canonical,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'proposal':str(proposal),'recorder':str(rec),'reviewer':str(reviewer),'review_report':str(report),'commands':str(commands),'source_only_excluded':['verification/logs/rocq-parallel-joint-driver-foreign-step-design-v1.json'],'exact_stage_paths':stage,'stage_path_count':len(stage),'stage_file':'verification/logs/.main4432-stage','post_prepare_receipt':applied,'scope':scope,'historical_status_correction':historical,'status_replacement':{'old_computed_paragraph':oldparagraph,'new_computed_paragraph':newparagraph,'appended_paragraph':append},'results_changes':['recorded_utc','latest_rocq_source_sha256 = 4,434 exact source/registration inputs','latest_source_sha256 additive own source/evidence','latest_checks.rocq_parallel_selected_record_call','current_checked_boundaries.rocq_main only'],'global_index_scope':'Exact main closure and own staged candidates only; no unrelated global mismatch or repair claimed. Root previously verified zero mismatches after saved reconciliation.','original_registration_sha256':{k:baseline[k] for k in regpins},'proposed_registration_sha256':regpins,'accepted_recorder_template':'verification/logs/rocq-parallel-concrete-record-native-record-v1.py','accepted_recorder_template_sha256':'745f993ade1dfcb8956a73d5b8fb81dfb068e0a1d19e365bdeeefeba0d4bc599','no_Docker_parent_compiler_checker_Git_mutation_performed':True,'no_recorder_execution_or_shared_file_writes':True,'final_recursive_audit_required':True,'full_port_complete':False}
put(planpath,plan)
print(json.dumps({'plan_sha256':sha(planpath),'stage_paths':len(stage),'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'own_artifact_paths':len(paths),'shared_files_untouched':True},indent=2))
