"""Freeze actual failed initial capture and separately scoped source progress."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=Path(__file__).parent;D=E/'persistent-string-promotion-boundary-selection-v10-draft'
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
config=doc(O/'inputs.json');records=[]
for p,h,field in config['records']:
 j=doc(p,h);assert j[field]is True and j.get('blocking_findings',[])==[]
 assert j['proof_acceptance']is j['full_port_complete']is False;records.append(j)
 for q,sha in j.get('checked_files',{}).items():read(q,sha)
for p,h in config['manifests']:
 for q,sha in doc(p,h)['files'].items():read(q,sha)
for p in config['lists']:
 for line in read(p).decode().splitlines():
  q=R/line;assert str(q.relative_to(R))==line;read(q)
for directory in config['directories']:
 for p in sorted(Path(directory).iterdir()):assert p.is_file()and not p.is_symlink();read(p)
for p in config['extra_files']:read(p)
failure=records[0]
assert failure['actual_tool_session']==47763 and failure['actual_tool_terminal_exit_code']==1
assert failure['first_pass_metadata_verified']is True and failure['captured_input_count']==15714 and failure['captured_input_bytes']==1879111469
assert failure['second_full_read_count']==failure['final_identity_check_count']==0
for k in ['actual_full_preparation_accepted','current_physical_identity_accepted','physical_payload_reread_performed','current_process_absence_observed','gate_issued','compiler_launch_authorized']:assert failure[k]is False
capture=L=E/'persistent-string-promotion-boundary-preparation-root-launch-v10'
collection=doc(L/'tool-terminal-collection.json','7ab7462985ec503f18fb9502b2dfbc52e4f520218ab7560498015785638d83a7')
assert len(collection)==11 and len(collection['collections'])==1
assert collection['start']['tool_result']['chunk_id']=='6ec702'and collection['tool_result']['chunk_id']=='254d17'
review_collection=doc(E/'persistent-string-promotion-v13-initial-capture-failure-root-v1/actual-tool-collection.json')
assert len(review_collection)==11 and review_collection['session_id']==48934 and review_collection['tool_result']['exit_code']==0
assert json.loads(review_collection['tool_result']['output'])['root_failure_disposition']==ref(config['records'][0][0])
freeze=E/'name-string-preparation-v7-syntax-candidate-v1/freeze.json'
read(freeze,'f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c');assert sizes[str(freeze)]==937
binding=doc(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f')
assert str(freeze)not in binding['input_refs']and len(binding['input_refs'])==15714
assert len(binding['post_disposition_jobs'])==13 and binding['post_disposition_jobs'][-1]['session_id']==87576
assert records[7]['distinct_union_required_refs']==2989 and records[7]['union_selected_exact']==2988
assert records[7]['not_a_full_dynamic_closure_proof']is True
assert records[6]['old_selected_paths_preserved']==15714 and records[6]['keep_absent_destination_v10']is True
read(Path(__file__))
inventory=save(O/'inventory.json',{'schema':'promotion_v13_capture_failure_checkpoint_inventory_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'external_metadata_allowlist':EXTERNAL,'selected_payloads_not_reopened':True,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'promotion_v13_capture_failure_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,'review_records':[ref(p)for p,h,f in config['records']],
 'metadata_source_files_rehashed':len(checked),'metadata_source_bytes_rehashed':sum(sizes.values()),'actual_capture_session':47763,'actual_capture_exit_code':1,'actual_capture_return_count':2,'actual_capture_collection':ref(L/'tool-terminal-collection.json'),
 'first_pass_files':15714,'first_pass_bytes':1879111469,'second_pass_files':0,'final_identity_checks':0,'failure_disposition':ref(config['records'][0][0]),'failure_metadata_validation_session':48934,'failure_metadata_validation_exit_code':0,
 'missing_runtime_input':ref(freeze),'missing_runtime_input_bytes':937,'failure_is_omission_not_hash_conflict':True,'scoped_static_required_refs':2989,'scoped_static_selected_exact':2988,'full_dynamic_closure_proved':False,
 'independent_staged_wrapper_checks':1319,'independent_staged_wrapper_rejection_cases':40,'staged_wrapper_not_operationally_instantiated':True,'pure_success_verifier_source_checks':599,'pure_success_verifier_independent_checks':653,'success_verifier_not_invoked_on_failed_capture':True,
 'retry_preserves_all_old_selected_paths':15714,'retry_keeps_unused_materializer_destination_v10':True,'retry_requires_fresh_capture_source_request_launch_and_binding_paths':True,'retry_not_generated_or_admitted':True,
 'ordinary_proof_audit_archive_history_jobs_unchanged':13,'actual_full_preparation_accepted':False,'current_physical_snapshot_accepted':False,'new_compiler_or_kernel_job_run':False,'final_U_K_R_admission':False,'proof_acceptance':False,'full_port_complete':False}
checkpoint=save(C/'persistent-string-promotion-v13-capture-failure-root-checkpoint-v1.json',record)
paths=sorted({str(Path(p).relative_to(R))for p in checked if Path(p).is_relative_to(R)}|{str(Path(x['path']).relative_to(R))for x in [inventory,checkpoint]})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
print(json.dumps({'checkpoint':checkpoint,'files_rehashed':len(checked),'bytes_rehashed':sum(sizes.values()),'finite_commit_paths':len(paths),'full_port_complete':False},sort_keys=True))
