"""Seal independent metadata review and inert integration supplement."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent;A=H.parent/'attempt02';checked={}
def read(p,h=None):
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
review=doc(H/'review.json','670b2adced0635dc88d40291b96fa71d940a4c0be3a95cdefb39b9d12a31cae7')
assert review['review_passed']is True and review['check_count']==39 and review['blocking_findings']==[]
for p,h in review['checked_files'].items():read(Path(p),h)
terminal=doc(H/'tool-return.json');assert terminal['tool']=='exec_command'and terminal['tool_result']['chunk_id']=='6cb4ab'and terminal['tool_result']['exit_code']==0 and 'session_id'not in terminal['tool_result']
summary=json.loads(terminal['tool_result']['output']);assert summary['sha256']==checked[str(H/'review.json')]and summary['checks']==39
history=doc(A/'history.json','d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891')
validation=doc(A/'validation.json','10867f0d1e610746c44886c5dd087ce0a4af88039c42790149cd1513f24ef8e0')
fragment=doc(A/'preservation-job-fragment.json','0b54816dda5b4fbfbe76b5de39de704575a8c5d1d93a1117ec512f41624b7f6f')
contract=doc(A/'integration-contract.json')
read(A/'build-integration.py');it=doc(A/'integration-tool-collection.json')
assert set(fragment)==set('session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation'.split()) and len(fragment)==13
assert fragment['session_id']==64642 and type(fragment['session_id'])is int and fragment['role']=='whole_failed_generation_preservation'
assert fragment['exit_code']==0 and type(fragment['exit_code'])is int and fragment['preservation']is None
assert fragment['actual_command_count']==1 and type(fragment['actual_command_count'])is int and fragment['all_command_receipts_listed']is True
assert fragment['collection']==history['actual_tool_collection']and fragment['outcome']==history['outer_outcome']
assert fragment['control_pids']==history['new_controls']==[109912,109914,109915,109916]
assert fragment['receipt_refs']==[{k:history['command_receipts'][0][k]for k in ('path','sha256')}]
assert fragment['collection_schema']=='promotion_generation5_preservation_actual_tool_terminal_collection_v1' and fragment['outcome_schema']=='promotion_generation5_preservation_outer_outcome_v1'
assert validation['checked_files'][fragment['launch_start']['path']]==fragment['launch_start']['sha256']=='dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b'
assert contract['history_delta']==review['history']and contract['validation']==review['validation']and contract['preservation_job_fragment']=={'path':str(A/'preservation-job-fragment.json'),'sha256':checked[str(A/'preservation-job-fragment.json')]}
assert all(contract[k]is False for k in ('complete_root_post_disposition_history_created','future_admission_anchor_finalized','fresh_current_absence_observed','ordinary_job_added_for_metadata_helpers','compiler_launch_authorized','proof_acceptance','full_port_complete','per_poll_local_timestamps_available','per_poll_clock_chronology_claimed'))
assert contract['independent_archive_acceptance_and_root_final_disposition_pending']is True and contract['unchanged_prior_job_vectors_required']is True
assert contract['required_complete_historical_leaders']==467 and contract['required_complete_controls']==42
supplement=save(H/'integration-supplement.json',{'schema':'generation5_post_history_independent_inert_fragment_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review_passed':True,'blocking_findings':[],'closed_job_fields':13,'fragment':contract['preservation_job_fragment'],'history':review['history'],'contract':{'path':str(A/'integration-contract.json'),'sha256':checked[str(A/'integration-contract.json')]},'scope':'Exact successful64642 inert job fragment derived from retained metadata. This is not complete post-disposition history and grants no runtime authority. Both failed73700 preservation disposition and explicit generation5 untimed collection route remain required.','complete_root_post_disposition_history_created':False,'runtime_route_validated':False,'proof_acceptance':False,'full_port_complete':False})
read(H/'integration-supplement.json',supplement['sha256']);read(Path(__file__))
manifest=save(H/'manifest.json',{'schema':'generation5_post_history_independent_review_manifest_v1','checked_files':checked,'review':{'path':str(H/'review.json'),'sha256':checked[str(H/'review.json')]},'integration_supplement':supplement,'source_and_retained_metadata_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'generation5_post_history_independent_review_freeze_v1','manifest':manifest,'review':{'path':str(H/'review.json'),'sha256':checked[str(H/'review.json')]},'integration_supplement':supplement,'check_count':39,'runtime_input_map_rehashed':False,'archive_bytes_read_hashed_or_decoded':False,'future_admission_anchor_finalized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'integration_supplement':supplement,'files':len(checked),'checks':39,'full_port_complete':False},sort_keys=True))
