from pathlib import Path
import json,hashlib,shutil,datetime
W=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight');R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-install-spawn-prefix';D=N/'main4420-save-candidate-v1'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
def put(p,v):assert not p.exists(),p;p.write_text(json.dumps(v,indent=2)+'\n')
static=L/(S+'-native-save-static-v1.json');assert sha(static)=='e82daef0cbd79318a270e9bafd87a62cdcd4ee3d8c7d204c26e7b3db9f7b9dfe';st=load(static);cp=load(D/'closure-checkpoint.json');a=load(L/(S+'-native-audit-proposal-v2.json'))
assert cp['module_count']==len(cp['objects'])==4420 and cp['assumption_categories']=='all four empty'
paths=dict(st['artifact_paths_sha256']);paths[str(static.relative_to(R))]=sha(static)
# Preserve the source of candidate preparation without executing the recorder.
for src,name in [(Path('/tmp/conleche-prepare-main4420-save-static-v1.py'),S+'-save-prepare-static-v1.py'),(Path(__file__),S+'-save-freeze-v1.py')]:
 dst=L/name;assert not dst.exists();shutil.copyfile(src,dst);paths[str(dst.relative_to(R))]=sha(dst)
checkpoint=st['canonical_checkpoint'];assert not(R/checkpoint).exists()
baseline={p:sha(R/p)for p in ['verification/RESULTS.json','verification/STATUS.md','rocq/verify.sh','rocq/_CoqProject']}
assert {p:baseline[p]for p in a['original_registration_files']}==a['original_registration_files']
results=load(R/'verification/RESULTS.json');assert results['full_port_complete']is False and results['current_checked_boundaries']['rocq_main']==a['prior_checkpoint'].removeprefix('verification/')
assert 'rocq_parallel_install_spawn_prefix'not in results['latest_checks']
old_results=json.loads(json.dumps(results));frozen={**a['source_files'],**a['proposed_registration_files']}
assert len(frozen)==4422
for path,h in results['latest_rocq_source_sha256'].items():
 if path not in ['rocq/verify.sh','rocq/_CoqProject']:assert frozen[path]==h,path
new_input={**paths,checkpoint:sha(D/'closure-checkpoint.json')}
results['latest_rocq_source_sha256']=frozen
results['latest_source_sha256'].update(frozen);results['latest_source_sha256'].update(new_input)
results['recorded_utc']=cp['recorded_utc']
results['latest_checks']['rocq_parallel_install_spawn_prefix']={'command':'Verify 4,418 prior source/object pairs and 703 libraries; independently kernel-check both new targets using their exact successful attempt3 objects. Combined boundary: 4,420 modules.','exit_code':0,'log':cp['kernel_log'].removeprefix('verification/'),'manifest':checkpoint.removeprefix('verification/'),'scope':cp['scope'],'historical_source_status_correction':cp['historical_source_status_correction']}
results['current_checked_boundaries']['rocq_main']=checkpoint.removeprefix('verification/')
for key in old_results:
 if key not in ['recorded_utc','latest_rocq_source_sha256','latest_source_sha256','latest_checks','current_checked_boundaries']:assert results[key]==old_results[key],key
assert {k:v for k,v in results['latest_checks'].items()if k!='rocq_parallel_install_spawn_prefix'}==old_results['latest_checks']
assert {k:v for k,v in results['current_checked_boundaries'].items()if k!='rocq_main'}=={k:v for k,v in old_results['current_checked_boundaries'].items()if k!='rocq_main'}
put(D/'RESULTS.json',results)
s=(R/'verification/STATUS.md').read_text();start=s.index('Computed checking:');end=s.index('\n\n',start)
oldparagraph=s[start:end];newparagraph='Computed checking: '+cp['scope']+' Evidence: `'+checkpoint.removeprefix('verification/')+'`.'
paragraph='\nTwo new source modules for immutable worker-task origins and the spawn/drain/counter prefix passed their firstchecks and independent native kernel audit. The kernel audit took 19.65 seconds, peaked at 2,982,864 KiB RSS, and retained at least 82% system free memory; all four assumption categories are empty. Both exact successful attempt3 source/object pairs are retained, together with the two ordinary proof failures and their source versions. The cumulative target-checked main closure is 4,420 modules; the last full recursive audit remains 3,299 modules, so final integrated acceptance still requires a fresh recursive audit.\n\n'+cp['scope']+' '+cp['historical_source_status_correction']+' Evidence: `'+checkpoint.removeprefix('verification/')+'`.\n'
status=s[:start]+newparagraph+s[end:]+paragraph
assert not(D/'STATUS.md').exists();(D/'STATUS.md').write_text(status)
outputs={checkpoint:{'candidate':str(D/'closure-checkpoint.json'),'sha256':sha(D/'closure-checkpoint.json')},'verification/RESULTS.json':{'candidate':str(D/'RESULTS.json'),'sha256':sha(D/'RESULTS.json')},'verification/STATUS.md':{'candidate':str(D/'STATUS.md'),'sha256':sha(D/'STATUS.md')}}
for path,h in a['proposed_registration_files'].items():outputs[path]={'candidate':str(Path(a['proposed_registration_directory'])/Path(path).name),'sha256':h}
planpath=L/(S+'-native-save-plan-v1.json');recpath=L/(S+'-native-record-v1.py');reviewer=L/(S+'-native-save-review-v1.py');proposal=L/(S+'-native-save-proposal-v1.json');reviewreport=L/(S+'-native-save-review-v1.json')
extras=[str(x.relative_to(R))for x in [planpath,recpath,reviewer,proposal,reviewreport]]
stage=sorted(set(paths)|set(outputs)|set(extras));assert len(stage)==len(set(stage))
plan={'status':'frozen_host_only_main4420_additive_recording_proposal_unexecuted','expected_git_head_reported_by_root':'8fdb70eed6fa6adc27e51eb85f2712af94919f1c','head_read_performed':False,'baseline_shared_sha256':baseline,'immutable_artifact_sha256':paths,'outputs':outputs,'checkpoint':checkpoint,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'proposal':str(proposal),'recorder':str(recpath),'reviewer':str(reviewer),'review_report':str(reviewreport),'exact_stage_paths':stage,'stage_path_count':len(stage),'stage_file':'verification/logs/.main4420-stage','post_prepare_receipt':'verification/logs/'+S+'-recording-applied-v1.json','scope':cp['scope'],'historical_status_correction':cp['historical_source_status_correction'],'status_replacement':{'old_computed_paragraph':oldparagraph,'new_computed_paragraph':newparagraph,'appended_paragraph':paragraph},'results_changes':['recorded_utc','latest_rocq_source_sha256 = exact 4,422 source/registration inputs','latest_source_sha256 additive own source/evidence only','latest_checks.rocq_parallel_install_spawn_prefix added','current_checked_boundaries.rocq_main replaced only'],'unrelated_hol_index_mismatches':'Root reported four inherited unrelated HOL index mismatches at X64 save. This recorder neither repairs them nor asserts a global index match; exact main closure and own stage candidates only are checked.','no_Docker_parent_compiler_checker_Git_action_performed':True,'no_recorder_execution_or_shared_file_writes':True,'final_recursive_audit_required':True,'full_port_complete':False}
# Include the actual post-record receipt as a future exact stage path; it records output hashes, not proof evidence.
plan['exact_stage_paths']=sorted(stage+[plan['post_prepare_receipt']]);plan['stage_path_count']=len(plan['exact_stage_paths'])
put(planpath,plan)
print(json.dumps({'plan':str(planpath),'plan_sha256':sha(planpath),'stage_paths':plan['stage_path_count'],'baseline_shared_sha256':baseline,'checkpoint_candidate_sha256':sha(D/'closure-checkpoint.json'),'outputs':outputs},indent=2))
