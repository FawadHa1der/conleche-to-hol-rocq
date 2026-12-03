"""Prepare private Main4426 candidate bytes only; no shared registration or Git action."""
from pathlib import Path
import copy,datetime,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native'
S='rocq-parallel-spawn-task';D=N/'main4426-save-candidate-v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def write(p,text):
 assert not p.exists(),p
 p.write_text(text)
def put(p,obj):write(p,json.dumps(obj,indent=2)+'\n')
P=L/(S+'-native-audit-proposal-v1.json');p=load(P);rawp=Path(p['audit_receipt']);raw=load(rawp)
C=R/p['prior_checkpoint'];prior=load(C)
assert sha(P)=='1a82a6e632ff5f54d011d23cab491ae826b868ef89065c3a69d9fecae4c8337b'
assert sha(rawp)=='a66a1ddbd6551fd81d2d3b559d7c688187e8faf4a4db6018dde8a9706643cb15'
assert sha(C)==p['prior_checkpoint_sha256']=='809b6b6f7e6d398274303fb229d64e7286142ab737e56587764acfc457969602'
assert raw['exit_code']==0 and raw['checker_exited_and_reaped'] and raw['all_four_assumption_categories_empty']
assert not raw['resource_stop'] and raw['monitor_error'] is None
assert raw['new_objects']==p['new_objects']==load(p['audited_objects_output'])
assert raw['command']==p['command'] and raw['environment']==p['native_environment'] and raw['guards']==p['guards']
assert raw['proposal_sha256']==sha(P) and raw['helper_sha256']==p['helper_sha256']
log=R/raw['kernel_log'];assert sha(log)==raw['kernel_log_sha256']=='ec118365f1a1e2e5d524d10f24aa725ca7ea237d310aa68cf9d370a2b2fa1c1a'
text=log.read_text()
for label in ['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']:
 assert re.search(re.escape(label)+r'\s*<none>',text)
assert not re.search(r'(^|\n)(?:Error:|Fatal error:|RESOURCE STOP|MONITOR ERROR)',text)
assert 'MAIN4426_KERNEL_AUDIT exit=0 seconds=23.69 peakKiB=3890048' in text
assert (raw['seconds'],raw['peak_rss_kib'],raw['minimum_host_memory_free_percentage'])==(23.69,3890048,83)
for name in [S+'-root-prebuild-review-v1.json',S+'-native-root-preaudit-review-v1.json',S+'-attempt2-root-terminal-review-v1.json']:
 src=Path('/tmp')/name;dst=L/name;assert src.exists() and not dst.exists()
 shutil.copyfile(src,dst)
assert sha(L/(S+'-native-root-preaudit-review-v1.json'))==sha(L/(S+'-native-preaudit-review-v1.json'))=='19a1b0ca1fe3787e5298658760c8dc805acf45da61ffdbda9f3d0104da401978'
assert sha(L/(S+'-attempt2-root-terminal-review-v1.json'))=='2dfab3bbdb5d1ce0097bb70f334fc17835fbba1f757955708164aa56fe4fe73b'
assert not Path(p['original_missing_firstcheck_receipt']).exists()
assert not D.exists();D.mkdir()
mods=p['new_modules'];baseline={path:sha(R/path) for path in ['verification/RESULTS.json','verification/STATUS.md','rocq/verify.sh','rocq/_CoqProject']}
for path in ['rocq/verify.sh','rocq/_CoqProject']:assert baseline[path]==prior['files'][path]
reg=(R/'rocq/verify.sh').read_text();needle='coqc -R . ConLeche SourceParallelMainStoredDrain.v\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle+''.join('coqc -R . ConLeche '+m+'.v\n' for m in mods))
needle='  ConLeche.SourceParallelMainStoredDrain\n';assert reg.count(needle)==1
reg=reg.replace(needle,needle.rstrip('\n')+' \\\n'+''.join('  ConLeche.'+m+(' \\\n' if i<len(mods)-1 else '\n') for i,m in enumerate(mods)))
write(D/'verify.sh',reg)
write(D/'_CoqProject',(R/'rocq/_CoqProject').read_text().rstrip()+'\n'+''.join(m+'.v\n' for m in mods)+'\n')
regpins={'rocq/verify.sh':sha(D/'verify.sh'),'rocq/_CoqProject':sha(D/'_CoqProject')}
scope=('Two conditional source proofs couple spawn-origin allocation with the matching Working task cell in one common runtime, ledger, task table and typed drain reference. '
 'Worker advancement and publication use the selected stored outer program counter. Both directions of ledger/cell correspondence and exact registered drain-reference replies are derived from that same reachable source state. '
 'The two targets passed independent native kernel checking with exact reuse of 4,424 audited dependency pairs, yielding a 4,426-module cumulative target-checked main boundary; all four assumption categories are empty. '
 'The prior Main.finish remains a constructed successful-flush erasure witness, not a derived full driver trace. '
 'Commit/driver transport beyond CommitReady, the ordered task-list/ledger connection, and selection of every nested foreign primitive by a stored worker/main program counter remain open. '
 'The reader-only interval remains explicit. Native reference/task/shared-object identity, abstract actor-to-thread correspondence and actor separation, initialized runtime construction, marked installation, IO-error-producing workers, fairness and termination remain separate obligations. '
 'Installed steps retain noMark=true. Full-port completion and the final recursive audit remain open.')
historical=('Immutable creation-time source/proposal labels saying uncompiled or no kernel acceptance are historical. '
 'Attempt1 failed ordinary State tactic inference. Attempt2 compiled both modules successfully and reaped the strict builder with exit 0, then its metadata wrapper exited 1 on assert verify_retained(), whose result is None. '
 'The original attempt2 receipt remains absent; raw log/stdout, wrapper failure, separate terminal reconstruction and both exact source/object pairs are preserved. '
 'State changed only three explicit pre-state tactic arguments; Reference is byte-unchanged, with all theorem statements, definitions and imports unchanged. '
 'The independent kernel audit subsequently passed both final pairs; no failed wrapper exit or missing receipt has been rewritten as a success.')
paths={str(q.relative_to(R)):sha(q) for q in sorted(L.glob(S+'-*')) if q.is_file() and '-order-source-' not in q.name}
for m,row in p['new_objects'].items():paths['rocq/'+m+'.v']=row['source_sha256']
cp=copy.deepcopy(prior)
cp.update(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='Passed kernel audit of every new target with exact audited dependency reuse',audit_kind='target-only with audited dependency reuse',module_count=4426,new_modules=mods,changed_prior_modules=[],files={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in p['new_objects'].items()},**regpins},kernel_log=raw['kernel_log'],kernel_log_sha256=sha(log),compile_logs={m:{'log':str(Path(row['log']).relative_to(R)),'sha256':row['log_sha256']} for m,row in p['firstcheck_records'].items()},compile_seconds=round(sum(x['module_seconds'] for x in p['firstcheck_records'].values()),2),compile_peak_rss_kib=max(x['module_peak_rss_kib'] for x in p['firstcheck_records'].values()),kernel_seconds=raw['seconds'],peak_rss_kib=raw['peak_rss_kib'],kernel_minimum_system_memory_free_percentage=raw['minimum_host_memory_free_percentage'],scope=scope,explicit_remaining_boundaries=p['explicit_remaining_boundaries'],historical_source_status_correction=historical,previous_source_object_pairs_verified=4424,prior_identity_check={'checkpoint':p['prior_checkpoint'],'checkpoint_sha256':p['prior_checkpoint_sha256'],'saved_commit_reported_by_root':'c7ec72e9ed8d232b6b8d4d33e711f0dc13b27256','Git_read_not_performed':True},unaffected_prior_objects_preserved=4424,compile_evidence_kind=p['firstcheck_evidence_kind'],successful_firstcheck_evidence=p['firstcheck_records'],native_audit_proposal=str(P.relative_to(R)),native_audit_proposal_sha256=sha(P),native_raw_receipt=str(rawp.relative_to(R)),native_raw_receipt_sha256=sha(rawp),kernel_command=raw['command'],native_guards=raw['guards'],kernel_checker_exited_and_reaped=True,kernel_helper_terminal_status_reported_by_root={'session':37884,'exit_code':0,'reaped':True},objects={**prior['objects'],**p['new_objects']},full_port_complete=False,fully_recursive_audited_module_count=3299,final_recursive_audit_required=True)
cp['local_build_terminal_distinction']={'strict_builder_exit_code':0,'wrapper_exit_code':1,'original_attempt2_receipt_absent':True,'terminal_reconstruction':p['terminal_reconstruction'],'terminal_reconstruction_sha256':p['terminal_reconstruction_sha256'],'root_final_source_review':p['root_final_source_review'],'root_final_source_review_sha256':p['root_final_source_review_sha256']}
assert len(cp['objects'])==4426
cp['controlled_local_build_evidence']={path:h for path,h in paths.items() if any(x in path for x in ['attempt1','attempt2','source-proposal-v','-development-','terminal-review'])}
cp['transcription_files']={**prior.get('transcription_files',{}),**{path:h for path,h in paths.items() if path.startswith('verification/')}}
for path,h in cp['transcription_files'].items():assert sha(R/path)==h,path
canonical='verification/logs/'+S+'-closure-checkpoint.json';assert not (R/canonical).exists();put(D/'closure-checkpoint.json',cp)
old=load(R/'verification/RESULTS.json');results=copy.deepcopy(old)
assert old['full_port_complete'] is False and old['current_checked_boundaries']['rocq_main']==p['prior_checkpoint'].removeprefix('verification/')
frozen={**{'rocq/'+m+'.v':row['source_sha256'] for m,row in cp['objects'].items()},**regpins};assert len(frozen)==4428
for path,h in old['latest_rocq_source_sha256'].items():
 if path not in regpins:assert frozen[path]==h,path
results['recorded_utc']=cp['recorded_utc'];results['latest_rocq_source_sha256']=frozen
results['latest_source_sha256'].update({**frozen,**paths,canonical:sha(D/'closure-checkpoint.json')})
key='rocq_parallel_spawn_task';assert key not in results['latest_checks']
results['latest_checks'][key]={'command':'Reuse 4,424 exact audited dependency pairs and 703 copied libraries; independently check the two exact local-pass pairs. Strict builder exit 0 and metadata wrapper exit 1 remain distinct. Combined boundary 4,426 modules.','exit_code':0,'log':cp['kernel_log'].removeprefix('verification/'),'manifest':canonical.removeprefix('verification/'),'scope':scope,'historical_source_status_correction':historical}
results['current_checked_boundaries']['rocq_main']=canonical.removeprefix('verification/');put(D/'RESULTS.json',results)
status=(R/'verification/STATUS.md').read_text();start=status.index('Computed checking:');end=status.index('\n\n',start);oldparagraph=status[start:end]
newparagraph='Computed checking: '+scope+' Evidence: `'+canonical.removeprefix('verification/')+'`.'
append=('\nThe coupled spawn/task State and typed drain Reference modules passed their local compilers and independent native kernel audit. The audit took 23.69 seconds, peaked at 3,890,048 KiB RSS, and retained at least 83% system free memory, with all four assumption categories empty. '
 'The cumulative main target boundary is 4,426 modules; the last full recursive audit remains 3,299 modules. The ordinary failed attempt, metadata-wrapper failure, absent original attempt2 receipt and all source versions are preserved.\n\n'+scope+' '+historical+' Evidence: `'+canonical.removeprefix('verification/')+'`.\n')
write(D/'STATUS.md',status[:start]+newparagraph+status[end:]+append)
outputs={canonical:{'candidate':str(D/'closure-checkpoint.json'),'sha256':sha(D/'closure-checkpoint.json')},'verification/RESULTS.json':{'candidate':str(D/'RESULTS.json'),'sha256':sha(D/'RESULTS.json')},'verification/STATUS.md':{'candidate':str(D/'STATUS.md'),'sha256':sha(D/'STATUS.md')},**{path:{'candidate':str(D/Path(path).name),'sha256':h} for path,h in regpins.items()}}
planpath=L/(S+'-native-save-plan-v1.json');rec=L/(S+'-native-record-v1.py');reviewer=L/(S+'-native-save-review-v1.py');proposal=L/(S+'-native-save-proposal-v1.json');report=L/(S+'-native-save-review-v1.json');commands=L/(S+'-native-save-commands-v1.json');applied='verification/logs/'+S+'-recording-applied-v1.json'
extra=[str(q.relative_to(R)) for q in [planpath,rec,reviewer,proposal,report,commands]]
stage=sorted(set(paths)|set(outputs)|set(extra)|{applied})
plan={'status':'frozen_host_only_main4426_additive_recording_proposal_unexecuted','expected_git_head_reported_by_root':'ed8744cdac20373261f43650483ee3e65bee7e20','head_read_performed':False,'baseline_shared_sha256':baseline,'immutable_artifact_sha256':paths,'outputs':outputs,'checkpoint':canonical,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'proposal':str(proposal),'recorder':str(rec),'reviewer':str(reviewer),'review_report':str(report),'commands':str(commands),'source_only_excluded':['rocq/SourceParallelSpawnTaskOrder.v','verification/logs/'+S+'-order-source-proposal-v1.json','verification/logs/rocq-parallel-joint-driver-foreign-step-design-v1.json'],'exact_stage_paths':stage,'stage_path_count':len(stage),'stage_file':'verification/logs/.main4426-stage','post_prepare_receipt':applied,'scope':scope,'historical_status_correction':historical,'status_replacement':{'old_computed_paragraph':oldparagraph,'new_computed_paragraph':newparagraph,'appended_paragraph':append},'results_changes':['recorded_utc','latest_rocq_source_sha256 = 4,428 exact source/registration inputs','latest_source_sha256 additive own source/evidence','latest_checks.rocq_parallel_spawn_task','current_checked_boundaries.rocq_main only'],'global_index_scope':'Exact main closure and own staged candidates only; no unrelated global mismatch or repair claimed. Root previously verified zero mismatches after saved reconciliation.','original_registration_sha256':{k:baseline[k] for k in regpins},'proposed_registration_sha256':regpins,'accepted_recorder_template':'verification/logs/rocq-parallel-main-stored-drain-native-record-v1.py','accepted_recorder_template_sha256':'8ac2e1ebbbd9df7401779a115a9141d9f998607e2a08b203c14fb760b14b33ce','no_Docker_parent_compiler_checker_Git_mutation_performed':True,'no_recorder_execution_or_shared_file_writes':True,'final_recursive_audit_required':True,'full_port_complete':False}
put(planpath,plan)
print(json.dumps({'plan_sha256':sha(planpath),'stage_paths':len(stage),'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'own_artifact_paths':len(paths),'shared_files_untouched':True},indent=2))
