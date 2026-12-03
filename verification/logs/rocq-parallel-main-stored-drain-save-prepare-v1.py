"""Prepare private Main4424 candidate bytes only; no shared registration or Git action."""
from pathlib import Path
import copy,datetime,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native'
S='rocq-parallel-main-stored-drain';D=N/'main4424-save-candidate-v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def write(p,text):
 assert not p.exists(),p
 p.write_text(text)
def put(p,obj):write(p,json.dumps(obj,indent=2)+'\n')
P=L/(S+'-native-audit-proposal-v1.json');p=load(P);rawp=Path(p['audit_receipt']);raw=load(rawp)
C=R/p['prior_checkpoint'];prior=load(C)
assert sha(P)=='e83d69fb7d9be1c87306ee3a179eac8d778e081e408b36556b56249408c18f81'
assert sha(rawp)=='c4d14437a5237fa5e47069fc259b4f7ab2dd29253741064f8e8a7d8f7cf6ec67'
assert sha(C)==p['prior_checkpoint_sha256']=='6bbe9c7344b8feba7deae062e2daa1f27c4d9dcc874c7f8006eb7b1088bdbc0a'
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert not raw['resource_stop'] and raw['monitor_error'] is None
assert raw['new_objects']==p['new_objects']==load(p['audited_objects_output'])
assert raw['command']==p['command'] and raw['environment']==p['native_environment'] and raw['guards']==p['guards']
assert raw['proposal_sha256']==sha(P) and raw['helper_sha256']==p['helper_sha256']
log=R/raw['kernel_log'];assert sha(log)==raw['kernel_log_sha256']=='84ccff4773f37601988f5514ca61310c00309a363ecdeef42bf16dba81e85d1d'
text=log.read_text()
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',text)
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',text)
assert 'MAIN4424_KERNEL_AUDIT exit=0 seconds=23.67 peakKiB=3832112' in text
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(23.67,3832112,82)
for name in [S+'-root-prebuild-review-v1.json',S+'-root-prebuild-review-v3.json',S+'-native-root-preaudit-review-v1.json']:
 src=Path('/tmp')/name;dst=L/name;assert src.exists() and not dst.exists()
 shutil.copyfile(src,dst)
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='eeb31f902fb73414605a125a397b763852252bf60b27d38e15207e9a265e4953'
assert not D.exists();D.mkdir()
mods=p['new_modules'];baseline={path:sha(R/path) for path in ['verification/RESULTS.json','verification/STATUS.md','rocq/verify.sh','rocq/_CoqProject']}
for path in ['rocq/verify.sh','rocq/_CoqProject']:assert baseline[path]==prior['files'][path]
reg=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelStoredTaskEffects.v\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods))
needle='  ConLeche.SourceParallelStoredTaskEffects\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
write(D/'verify.sh',reg)
write(D/'_CoqProject',(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n')
regpins={'rocq/verify.sh':sha(D/'verify.sh'),'rocq/_CoqProject':sha(D/'_CoqProject')}
scope=('Conditional source proofs connect actual typed drain-reference registration and reader-only get execution to the exact stored task-wait replies. '
 'The registered closure is derived from the initial no-op reference and the actual spawn-prefix set trace; each returned wait value comes from an exact Completed cell. '
 'The Main.finish conclusion is a constructed successful-flush erasure witness, not a derived full driver trace. '
 'The two new targets passed independent native kernel checking with exact reuse of 4,422 previously audited dependency pairs, yielding a 4,424-module cumulative target-checked main boundary and all four assumption categories empty. '
 'The reader-only interval and taskBefore table remain explicit operational inputs, not conclusions of a joint full-driver/runtime history. '
 'Native reference/task/shared-object identity, actor/thread mapping, spawn/worker table transport, primitive-level interleavings, marked installation, IO-error-producing workers, fairness/termination and initialized-runtime construction remain separate obligations. '
 'Stored installed steps retain noMark=true. Full-port completion and the final recursive audit remain open.')
historical=('Immutable source-plan fields and source comments describing these bodies as uncompiled record their creation-time status. '
 'ReadOnlyValue passed attempt2 after two explicit proof-local W.invoked argument instantiations; its pair was retained without rebuilding. '
 'Main passed attempt3 after adding the singleton Arith.PeanoNat import. Attempts1 and2 ordinary inference/notation failures and all source versions remain preserved. '
 'All theorem statements and definitions are unchanged. Both final pairs subsequently passed the independent target kernel audit; local passes alone were not kernel acceptance.')
paths={str(q.relative_to(R)):sha(q) for q in sorted(L.glob(S+'-*')) if q.is_file()}
for m,row in p['new_objects'].items():paths['rocq/'+m+'.v']=row['source_sha256']
cp=copy.deepcopy(prior)
cp.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='Passed kernel audit of every new target with exact audited dependency reuse',audit_kind='target-only with audited dependency reuse',module_count=4424,new_modules=mods,changed_prior_modules=[],files={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in p['new_objects'].items()},**regpins},kernel_log=raw['kernel_log'],kernel_log_sha256=sha(log),compile_logs={m:{'log':str(Path(row['log']).relative_to(R)),'sha256':row['log_sha256']} for m,row in p['firstcheck_records'].items()},compile_seconds=round(sum(x['module_seconds'] for x in p['firstcheck_records'].values()),2),compile_peak_rss_kib=max(x['module_peak_rss_kib'] for x in p['firstcheck_records'].values()),kernel_seconds=raw['seconds'],peak_rss_kib=raw['peak_rss_kib'],kernel_minimum_system_memory_free_percentage=raw['minimum_host_memory_free_percentage'],scope=scope,explicit_remaining_boundaries=p['explicit_remaining_boundaries'],historical_source_status_correction=historical,previous_source_object_pairs_verified=4422,prior_identity_check={'checkpoint':p['prior_checkpoint'],'checkpoint_sha256':p['prior_checkpoint_sha256'],'saved_commit_reported_by_root':'98d55c7ef85f7f3be30f86fe100b2fbf2752942f','Git_read_not_performed':True},unaffected_prior_objects_preserved=4422,compile_evidence_kind=p['firstcheck_evidence_kind'],successful_firstcheck_evidence=p['firstcheck_records'],native_audit_proposal=str(P.relative_to(R)),native_audit_proposal_sha256=sha(P),native_raw_receipt=str(rawp.relative_to(R)),native_raw_receipt_sha256=sha(rawp),kernel_command=raw['command'],native_guards=raw['guards'],kernel_checker_exited_and_reaped=True,kernel_helper_terminal_status_reported_by_root={'session':8565,'exit_code':0,'reaped':True},objects={**prior['objects'],**p['new_objects']},full_port_complete=False,fully_recursive_audited_module_count=3299,final_recursive_audit_required=True)
assert len(cp['objects'])==4424
cp['controlled_local_build_evidence']={path:h for path,h in paths.items() if any(x in path for x in ['attempt1','attempt2','attempt3','-source-proposal-v','-repair-'])}
cp['transcription_files']={**prior.get('transcription_files',{}),**{path:h for path,h in paths.items() if path.startswith('verification/')}}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
canonical='verification/logs/'+S+'-closure-checkpoint.json';assert not (R/canonical).exists();put(D/'closure-checkpoint.json',cp)
old=load(R/'verification/RESULTS.json');results=copy.deepcopy(old)
assert old['full_port_complete'] is False and old['current_checked_boundaries']['rocq_main']==p['prior_checkpoint'].removeprefix('verification/')
frozen={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**regpins};assert len(frozen)==4426
for path,h in old['latest_rocq_source_sha256'].items():
 if path not in regpins:assert frozen[path]==h,path
results['recorded_utc']=cp['recorded_utc'];results['latest_rocq_source_sha256']=frozen
results['latest_source_sha256'].update({**frozen,**paths,canonical:sha(D/'closure-checkpoint.json')})
key='rocq_parallel_main_stored_drain';assert key not in results['latest_checks']
results['latest_checks'][key]={'command':'Reuse 4,422 exact audited dependency pairs and 703 copied libraries; independently check both preserved new targets. ReadOnlyValue attempt2 is reused unchanged; Main passed attempt3. Combined boundary 4,424 modules.','exit_code':0,'log':cp['kernel_log'].removeprefix('verification/'),'manifest':canonical.removeprefix('verification/'),'scope':scope,'historical_source_status_correction':historical}
results['current_checked_boundaries']['rocq_main']=canonical.removeprefix('verification/');put(D/'RESULTS.json',results)
status=(R/'verification/STATUS.md').read_text();start=status.index('Computed checking:');end=status.index('\n\n',start);oldparagraph=status[start:end]
newparagraph='Computed checking: '+scope+' Evidence: `'+canonical.removeprefix('verification/')+'`.'
append=('\nThe two typed-reference/Main stored-drain modules passed their local firstchecks and independent native kernel audit. The audit took 23.67 seconds, peaked at 3,832,112 KiB RSS, and retained at least 82% system free memory, with all four assumption categories empty. '
 'The cumulative main target boundary is 4,424 modules; the last full recursive audit remains 3,299 modules. All ordinary failed attempts and source versions are preserved.\n\n'+scope+' '+historical+' Evidence: `'+canonical.removeprefix('verification/')+'`.\n')
write(D/'STATUS.md',status[:start]+newparagraph+status[end:]+append)
outputs={canonical:{'candidate':str(D/'closure-checkpoint.json'),'sha256':sha(D/'closure-checkpoint.json')},'verification/RESULTS.json':{'candidate':str(D/'RESULTS.json'),'sha256':sha(D/'RESULTS.json')},'verification/STATUS.md':{'candidate':str(D/'STATUS.md'),'sha256':sha(D/'STATUS.md')},**{path:{'candidate':str(D/Path(path).name),'sha256':h} for path,h in regpins.items()}}
planpath=L/(S+'-native-save-plan-v1.json');rec=L/(S+'-native-record-v1.py');reviewer=L/(S+'-native-save-review-v1.py');proposal=L/(S+'-native-save-proposal-v1.json');report=L/(S+'-native-save-review-v1.json');commands=L/(S+'-native-save-commands-v1.json');applied='verification/logs/'+S+'-recording-applied-v1.json'
extra=[str(q.relative_to(R)) for q in [planpath,rec,reviewer,proposal,report,commands]]
stage=sorted(set(paths)|set(outputs)|set(extra)|{applied})
plan={'status':'frozen_host_only_main4424_additive_recording_proposal_unexecuted','expected_git_head_reported_by_root':'f281d2cbace2a1fb9a81a6c3fe8b9bd9956154ab','head_read_performed':False,'baseline_shared_sha256':baseline,'immutable_artifact_sha256':paths,'outputs':outputs,'checkpoint':canonical,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'proposal':str(proposal),'recorder':str(rec),'reviewer':str(reviewer),'review_report':str(report),'commands':str(commands),'exact_stage_paths':stage,'stage_path_count':len(stage),'stage_file':'verification/logs/.main4424-stage','post_prepare_receipt':applied,'scope':scope,'historical_status_correction':historical,'status_replacement':{'old_computed_paragraph':oldparagraph,'new_computed_paragraph':newparagraph,'appended_paragraph':append},'results_changes':['recorded_utc','latest_rocq_source_sha256 = 4,426 exact source/registration inputs','latest_source_sha256 additive own source/evidence','latest_checks.rocq_parallel_main_stored_drain','current_checked_boundaries.rocq_main only'],'global_index_scope':'Exact main closure and own staged candidates only; no unrelated global mismatch or repair claimed. Root previously verified zero mismatches after saved reconciliation.','original_registration_sha256':{k:baseline[k] for k in regpins},'proposed_registration_sha256':regpins,'accepted_recorder_template':'verification/logs/rocq-parallel-worker-task-storage-native-record-v3.py','accepted_recorder_template_sha256':'13458e73af767132f5453aa212aa8d39fc88e417407917271b466731a6174662','no_Docker_parent_compiler_checker_Git_action_performed':True,'no_recorder_execution_or_shared_file_writes':True,'final_recursive_audit_required':True,'full_port_complete':False}
put(planpath,plan)
print(json.dumps({'plan_sha256':sha(planpath),'stage_paths':len(stage),'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'own_artifact_paths':len(paths),'shared_files_untouched':True},indent=2))
