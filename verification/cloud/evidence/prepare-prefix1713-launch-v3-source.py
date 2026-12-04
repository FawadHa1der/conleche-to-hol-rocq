"""Repository-only V3 recipe preparation. No actual prefix, archive or tool reads."""
from pathlib import Path
import json,hashlib,copy,ast
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');ROOT=C.parent.parent
E=C/'evidence/failed-main-prefix1713-launch-source-v3';E.mkdir(exist_ok=False)
seen={}
def raw(path):
 p=Path(path);assert p.is_relative_to(C) and p.suffix in ('.json','.py','.md','.log','.jsonl'),p
 b=p.read_bytes();seen[str(p)]=hashlib.sha256(b).hexdigest();return b
def read(path):return json.loads(raw(path))
def digest(path):raw(path);return seen[str(path)]
def desc(path):return {'path':str(path),'sha256':digest(path)}
def write(path,obj):Path(path).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
oldp=read(C/'failed-main-prefix1713-preparation-launch-candidate-v2.json');oldx=read(C/'failed-main-prefix1713-execute-launch-candidate-v2.json')
p=copy.deepcopy(oldp);x=copy.deepcopy(oldx)
producer=C/'rocq_failed_main_prefix_v4.py';common=C/'rocq_failed_main_prefix_common_v4.py';auditor=C/'review_rocq_failed_main_prefix_v4.py';runner=C/'linux_job.py'
newcore={str(q):digest(q) for q in (producer,common,auditor)}
rootreview=desc(C/'failed-main-prefix-root-source-review-v4.json');assert rootreview['sha256']=='50d09bf6918831c63666962732fe460823112d29e4b81e9a14f8b7ec3530c1fa'
peerreview=desc(C/'failed-main-prefix-independent-source-review-v4.json');assert peerreview['sha256']=='91de9821f2d9821eacd0d6ccadc0e07f9661709ef1d9c42a60fa083deb462c85'
origin=desc(C/'failed-main-prefix1713-origin-spec-v1.json');assert origin['sha256']=='8cc9b30e4bf298de5221141418685f2e2c809fadddbce5035c1f609606b78abf'
B=Path('/workspace/.proof-native/worker-count-decision-prefix1713-v3');prep_evidence=Path('/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v3-evidence')
prep_log='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v3.log';exe_log='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-execute-v3.log'
PYTHON=oldp['python']['path'];PYTHON_SHA=oldp['python']['sha256'];guard=raw(Path(oldp['guard_program']['path'])).decode()
allowed={str(runner):digest(runner),str(producer):newcore[str(producer)],str(auditor):newcore[str(auditor)]}
guard=guard.replace('"COQPATH", "ROCQPATH",','"PYTHONPATH", "PYTHONHOME", "PYTHONSTARTUP", "COQPATH", "ROCQPATH",')
lines=guard.splitlines();found=[i for i,l in enumerate(lines) if l.startswith('allowed = ')];assert len(found)==1;lines[found[0]]='allowed = '+repr(allowed);guard='\n'.join(lines)+'\n';ast.parse(guard)
gp=E/'guard-program-v3.py';gp.write_text(guard);guarddesc=desc(gp)
base=C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1'
latest={name:desc(base/name) for name in ['root-terminal-observation.json','outer-session-collection.json','outer-outcome.json','post-terminal-group-absence.json']}
assert latest['root-terminal-observation.json']['sha256']=='8d0eff187ccea7bdee754e17af6342e5decf75cfc420fa6ac7cca24f8c331070'
for name in ['receipt.json','request.json','command.log','samples.jsonl','admission.json','final-memory.json']:latest['raw-preservation-attempt/'+name]=desc(base/'raw-preservation-attempt'/name)
absence=read(Path(latest['post-terminal-group-absence.json']['path']));receipt=read(base/'raw-preservation-attempt/receipt.json');outcome=read(base/'outer-outcome.json');collection=read(base/'outer-session-collection.json');terminal=read(base/'root-terminal-observation.json')
assert len(absence['leaders'])==124 and collection['session_id']==2664 and collection['tool_result']['exit_code']==0 and outcome['outer_exit_code']==0
scheduling={'schema':'prefix1713_source_known_scheduling_boundary_v3','session_id':2664,'collected_exit_code':0,'group_count':124,'raw_observation_count':len(absence['observations']),'controls':latest,'last_receipt_identity':terminal['receipt'],'last_leader':receipt['leader'],'latest_absence_finished':absence['finished_utc'],'recorded_launcher_pid':absence['launcher_pid'],'all_later_jobs_require_explicit_terminal_collection_receipts_and_fresh_group_absence':True,'historical_boundary_is_current_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
gate={'required':True,'issuer':'root','one_shot_serial_slot_required':True,'gate_path':None,'gate_sha256':None,'canonical_gate_must_equal_lexical_path_inside_repository_evidence':True,'all_intervening_jobs_and_command_receipts_must_be_listed':True,'fresh_raw_absence_must_cover124_baseline_and_all_later_recorded_groups':True,'latest_known_session_at_preparation':2664,'future_HOL_V6_terminal_known':False,'future_HOL_V6_session':None,'no_readiness_inferred_from_source_clearance':True,'actual_root_wrapper_or_gate_created':False}
newrefs=[C/'failed-main-prefix-candidate-v4.json',C/'evidence/failed-main-prefix-candidate-v4/source-freeze.json',C/'evidence/failed-main-prefix-candidate-v4/manifest.json',C/'failed-main-prefix-root-source-review-v4.json',C/'failed-main-prefix-independent-source-review-v4.json',C/'failed-main-prefix1713-preparation-launch-candidate-v2.json',C/'failed-main-prefix1713-execute-launch-candidate-v2.json',C/'failed-main-prefix1713-root-launch-candidate-review-v2.json',C/'evidence/failed-main-prefix1713-execute-actual-v2/root-failure-observation.json',C/'evidence/failed-main-prefix1713-execute-actual-v2/tool-terminal-collection.json',C/'evidence/failed-main-prefix1713-execute-actual-v2/outer-outcome.json',C/'evidence/failed-main-prefix1713-execute-actual-v2/post-terminal-group-absence.json',C/'evidence/failed-main-prefix1713-execution-order-diagnosis-v2/report.json',C/'evidence/failed-main-prefix1713-execution-order-diagnosis-v2/manifest.json']
newpins={str(q):digest(q) for q in newrefs};newpins.update(newcore);newpins[guarddesc['path']]=guarddesc['sha256'];newpins.update({d['path']:d['sha256'] for d in latest.values()})
# Keep historical source/provenance inputs, including original1722 archive descriptors.
inputs={**oldp['expected_input_sha256_except_self'],**newpins}
for name,hashvalue in oldp['source_pins'].items():assert digest(C/name)==hashvalue,name
preserved={'v2_prepare':desc(C/'failed-main-prefix1713-preparation-launch-candidate-v2.json'),'v2_execute':desc(C/'failed-main-prefix1713-execute-launch-candidate-v2.json'),'v2_root_review':desc(C/'failed-main-prefix1713-root-launch-candidate-review-v2.json'),**oldp['preserved_predecessor_recipes']}
for q in (p,x):
 q.update(schema=q['schema'].removesuffix('_v2')+'_v3',status='source_candidate_not_authorized_or_launched',build=str(B),origin_spec=origin,root_source_clearance=rootreview,independent_source_clearance=peerreview,guard_program=guarddesc,new_request_schema='rocq_failed_main_prefix_request_v4',source_pins={**oldp['source_pins'],**{Path(k).name:v for k,v in newcore.items()}},scheduling_predecessor=scheduling,root_scheduling_gate=gate,preserved_predecessor_recipes=preserved)
 q['actual_preparation']=False;q['actual_execution']=False;q['new_request_sha256']=None;q['new_preflight_sha256']=None;q['actual_prefix_or_failed_build_read']=False;q['actual_path_absence_or_alias_checks_performed']=False;q['proof_lock_acquired']=False;q['resource_sufficiency_claimed']=False;q['certificate_exists']=False;q['proof_acceptance']=False;q['usable_as_origin']=False;q['full_port_complete']=False
 q['failed_prefix_v2_is_an_origin']=False;q['failed_prefix_v2_resumable']=False;q['fresh_V4_generation_required']=True
 q['expected_runtime_environment']={k:v.replace(oldp['build'],str(B)) for k,v in oldx['expected_runtime_environment'].items()}
 q['completed_auditor']={'path':str(auditor),'sha256':newcore[str(auditor)],'required_before_any_certificate_disposition':True,'future_origin_consumer_authorized':False}
 q['python']['origin']='unchanged pinned historical interpreter descriptor; actual recheck remains deferred'
prep_path=C/'failed-main-prefix1713-preparation-launch-candidate-v3.json';exe_path=C/'failed-main-prefix1713-execute-launch-candidate-v3.json'
producer_prepare=[PYTHON,'-I','-B','-c',guard,str(producer),newcore[str(producer)],'prepare','--origin-spec',origin['path'],'--origin-spec-sha256',origin['sha256'],'--build',str(B)]
p.update(outer_evidence=str(prep_evidence),outer_log=prep_log,producer_command_argv=producer_prepare,expected_input_sha256_except_self=dict(sorted(inputs.items())))
p['runner_input_paths']=sorted([*inputs,str(prep_path)])
p['runner_expected_output_paths']=[str(B/name) for name in oldp['output_coverage']['outer_runner_hashes_exact_bounded_controls']]
p['command_argv']=[PYTHON,'-I','-B','-c',guard,str(runner),allowed[str(runner)],'--cwd',str(ROOT),'--evidence',str(prep_evidence),'--timeout','1800','--rss-gib','2','--reserve-gib','7','--lock',oldp['shared_lock']]+[v for path in p['runner_input_paths'] for v in ('--input',path)]+[v for path in p['runner_expected_output_paths'] for v in ('--output',path)]+['--']+producer_prepare
p['prelaunch_requirements']=['Independent and root concrete-recipe review; root creates a separate one-shot wrapper/gate after collecting all intervening jobs.','Canonical root gate equals its lexical absolute repository-evidence path; bind its actual SHA, latest terminals and every command receipt.','Known2664 collection and124-group raw absence are historical scheduling evidence only; repeat fresh strict raw absence for all later groups and launcher PIDs.','Verify exact canonical interpreter, guard, V4 sources and all original-origin inputs; reject active Python/proof/loader overrides.','Require fresh canonical V3 build, preparation evidence, outer evidence and log; no alias, resume, replacement, or reuse of failed V2.','Use unchanged frozen shared runner and lock with1800seconds/2GiB+7GiB reserve; measured headroom>=9GiB and adequate actual disk.','Preparation executes no proof tool; reconstruct complete original origin and all1713 source/object/copy lineages before and after.','Collect actual terminal and raw receipt, then independently audit actual request/preflight/all copies; only then freeze a concrete execute record.']
p['launchable']=False
p['outer_launch_evidence'] = str(C/'evidence/failed-main-prefix1713-preparation-actual-v3')
write(prep_path,p)
x.update(preparation_candidate=desc(prep_path),outer_log=exe_log,inner_evidence=str(B/'evidence'),command_argv=None,new_request_sha256=None,new_preflight_sha256=None,actual_runtime_environment_manifest_sha256=None,launchable=False)
x['command_argv_template']=[PYTHON,'-I','-B','-c',guard,str(producer),newcore[str(producer)],'execute','--build',str(B),'--request-sha256',{'requires':'actual_verified_request_sha256'},'--preflight-sha256',{'requires':'actual_verified_preflight_sha256'}]
x['outer_launch_evidence']=str(C/'evidence/failed-main-prefix1713-execute-actual-v3')
x['completed_auditor_argv_template']=[PYTHON,'-I','-B','-c',guard,str(auditor),newcore[str(auditor)],'--result',str(B/'failed-main-prefix-result.json'),'--result-sha256',{'requires':'actual_successful_result_sha256'},'--request-sha256',{'requires':'actual_verified_request_sha256'},'--preflight-sha256',{'requires':'actual_verified_preflight_sha256'}]
x['future_steps']=['Root separately gates and collects successful fresh V4 preparation, then independent read-only verification of actual request/preflight and all copies.','Freeze a new concrete execute successor only after actual anchors exist; preserve this template with null anchors.','Root again gates all intervening collected jobs and fresh124-plus group absence; direct isolated producer has no outer shared lock.','Mandatory actual coqdep_sort and exact adjacency then full1713 recursive kernel under unchanged policies.','V4 result binds actual parsed sort list; separately run independent completed auditor and collect outer terminal plus post-exit group absence.','No original issuer/consumer or future reuse authority is changed by either recipe.']
write(exe_path,x)
write(E/'repository-inputs.json',seen)
write(E/'source-preparation.json',{'schema':'prefix1713_launch_v3_source_preparation_v1','preparation':desc(prep_path),'execute':desc(exe_path),'guard':guarddesc,'known_scheduling_boundary':scheduling,'source_only':True,'actual_preparation':False,'actual_execution':False,'original_origin_unchanged':True,'failed_V2_read_reused_or_mutated':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False})
print(json.dumps({'preparation':digest(prep_path),'execute':digest(exe_path),'guard':guarddesc,'inputs':len(inputs),'literal_prepare_argv_count':len(p['command_argv']),'baseline_raw_rows':len(absence['observations'])},indent=2))
