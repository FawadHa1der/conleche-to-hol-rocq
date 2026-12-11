"""Freeze concrete driver source plus bounded accepted-capture metadata context."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
FALSE={'execution_authorization':False,'compiler_launch_authorized':False,'actual_driver_executed':False,'actual_scan_executed':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def read(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.resolve()==p
 b=p.read_bytes();t=p.lstat();assert tuple(getattr(s,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))==tuple(getattr(t,k)for k in ('st_dev','st_ino','st_size','st_mtime_ns','st_ctime_ns'))
 return b
def ref(p,h=None):
 d=hashlib.sha256(read(p)).hexdigest();assert h is None or d==h;return {'path':str(p),'sha256':d}
def save(p,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();assert len(b)<=16*2**20
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
params=json.loads(read(H/'parameters.resolved.json'));gen=json.loads(read(H/'source-generation.json'));wc=json.loads(read(H/'writer-closure-requirements.json'))
assert gen['source']==ref(H/'review.py','49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920')
refs={
 'accepted_capture':ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'),
 'accepted_preparation':ref(E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json','17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09'),
 'accepted_history':ref(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'),
 'actual_capture_collection':ref(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/tool-terminal-collection.json','ec8b06e87f5ef977888cbd9a9fed3e1bad962f7b61df2eedb481b27ecac8c2c4'),
 'actual_capture_outcome':ref(E/'persistent-string-promotion-boundary-preparation-v9/outcome.json','da59e56b51a4073a0ad41b5f7c0fd5d472c1042977aafc064a272ab14517eb2d'),
 'post_root_source_review':ref(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json','8f859a025a673de539af8d6d8be4d6fca35091876574841f3ea6db56c0e8b044'),
 'component_root_source_review':ref(E/'persistent-string-promotion-driver-v5-component-root-review-v1/review.json','9a90799dcf04c5e3ec2930c8c42da73a7978ab11bf9caf156a0b5bcceab2acd6')}
accept=json.loads(read(Path(refs['accepted_capture']['path'])));post=json.loads(read(Path(refs['post_root_source_review']['path'])))
assert accept['issuer']=='root'and accept['actual_full_preparation_accepted']is True and accept['actual_tool_session']==15924 and type(accept['actual_tool_terminal_exit_code'])is int and accept['actual_tool_terminal_exit_code']==0
assert accept['preparation_result']==refs['accepted_preparation']and accept['history']==refs['accepted_history']and accept['tool_terminal_collection']==refs['actual_capture_collection']
assert accept['input_count']==13200 and accept['input_bytes_per_pass']==1930776005 and accept['complete_input_count_with_history']==13201
assert accept['proof_acceptance']is accept['full_port_complete']is False
assert post['issuer']=='root'and post['source_review_passed']is True and post['blocking_findings']==[]and post['proof_acceptance']is post['full_port_complete']is False
prepared=json.loads(read(Path(refs['accepted_preparation']['path'])));history=json.loads(read(Path(refs['accepted_history']['path'])))
assert prepared['history_ref']==refs['accepted_history']and prepared['history']==history
assert prepared['schema']=='persistent_string_promotion_v8_boundary_preparation_v1'and history['schema']=='persistent_string_promotion_post_disposition_history_v12'
assert len(history['jobs'])==11 and len(prepared['leaders'])==585 and len(prepared['required_absent_pids'])==59
assert history['all_known_control_pids']==prepared['required_absent_pids']and history['jobs'][3]['session_id']is None
assert [j['session_id']for j in history['jobs']]==params['post_disposition_job_sessions']
assert len(wc['required_writer_root_checked_files'])==65
required={}
for label,items in [('writer',wc['required_writer_root_checked_files']),('writerfixed',wc['fixed_source_control_pins']),('capture',accept['checked_files']),('post',post['checked_files']),('explicit',{r['path']:r['sha256']for r in refs.values()})]:
 for p,h in items.items():assert p not in required or required[p]==h;required[p]=h
context={'schema':'persistent_string_promotion_final_boundary_review_v5_concrete_source_context_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':gen['source'],'source_generation':ref(H/'source-generation.json'),'parameters':ref(H/'parameters.resolved.json'),'writer_closure_requirements':ref(H/'writer-closure-requirements.json'),'accepted_capture_metadata_observed':True,'accepted_preparation_field_history_has_11_jobs_585_groups_59_controls':True,'accepted_capture_and_review_context':refs,'required_root_driver_clearance_context_pins':dict(sorted(required.items())),'required_context_count':len(required),'complete65entry_writer_checked_map_preserved':True,'root_driver_clearance_obligation':'Include the complete required context map, especially writer65 and post43 checked maps and accepted capture metadata, in its checked_files and later actual capsule. This source freeze does not issue that capsule.','context_declared_payload_maps_recursively_followed':False,'historical_scaffold_interfaces_unchanged':True,'inert_templates_and_contract_runtime_hashes_remain_null_by_design':True,'actual_accepted_prepared_hash_is_recorded_only_in_this_context':True,'actual_capsule_not_generated':True,'selected_payload_contents_read':False,**FALSE}
cref=save(H/'concrete-source-context.json',context)
paths=sorted(p for p in H.rglob('*')if p.is_file()and p.name not in ('manifest.json','freeze.json','freeze-tool-return.json'))
files={str(p):ref(p)['sha256']for p in paths};files.update({r['path']:r['sha256']for r in refs.values()})
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_boundary_review_source_manifest_v5','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'source':gen['source'],'context':cref,**FALSE})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_boundary_review_source_freeze_v5','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'file_count':len(files),'source':gen['source'],'context':cref,'independent_final_source_review_pending':True,**FALSE})
print(json.dumps({'manifest':manifest,'freeze':freeze,'context':cref,'file_count':len(files),'required_root_clearance_context_count':len(required),'source':gen['source'],'selected_payload_contents_read':False,**FALSE},sort_keys=True))
