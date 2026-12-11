"""Freeze failed-capture accountability evidence, without positive preparation authority."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-';O=Path(__file__).parent;H=E/(P+'capture-v7-census-refusal-v1')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'results.json').read_text());t=json.loads((O/'review-tool-return.json').read_text());assert d['checks_passed']==32 and d['failure_accountability_review_passed']is True and d['blocking_findings']==[]
assert t['tool_result']['chunk_id']=='ab4ea7'and t['tool_result']['exit_code']==0 and 'session_id'not in t['tool_result']
assert json.loads(t['tool_result']['output'])=={'checks_passed':32,'checked_files':30,'failure_accountability_review_passed':True,'stat_count':7570,'stat_bytes':1638318523,'actual_full_preparation_accepted':False,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert sha(p)==h and Path(p).is_relative_to(C)and Path(p).stat().st_size<=16*2**20
for name in ('results.json','review-tool-return.json','seal-review.py'):checked[str(O/name)]=sha(O/name)
assert len(checked)==33
manifest={'schema':'promotion_capture_v7_census_refusal_independent_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['review-failure.py','git-restoration-evidence.json','current-stat-census.json','results.json','review-tool-return.json','seal-review.py'],'selected_payload_hashes_reverified':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};write(O/'manifest.json',manifest)
freeze={'schema':'promotion_capture_v7_census_refusal_independent_freeze_v1','manifest':ref(O/'manifest.json'),'details':ref(O/'results.json'),'checks_passed':32,'failure_accountability_review_passed':True,'actual_full_preparation_accepted':False,'actual_prepare_called':False,'current_process_absence_observed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False};write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=sha(O/'manifest.json');checked[str(O/'freeze.json')]=sha(O/'freeze.json')
restoration=json.loads((H/'restoration.json').read_text());rootpath=C/(P+'boundary-preparation-v7-census-failure-root-disposition-v1.json');root=json.loads(rootpath.read_text())
record={
 'schema':'persistent_string_promotion_capture_v7_census_failure_independent_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'failure_accountability_review_passed':True,'blocking_findings':[],
 'scope':'Independent accountability for failed capture39652: exact retained failure transcript/request, authenticated collision and historical Git restoration, and current size-only7570-leaf census. This is not successful preparation, process absence or retry admission.',
 'root_disposition':ref(rootpath),'tool_terminal_collection':root['tool_terminal_collection'],'failure_outcome':root['failure_outcome'],'restoration':ref(H/'restoration.json'),'restored_source':root['canonical_historical_helper_restored'],'preserved_colliding_source':root['collision_source'],'superseded_selection_root_review':root['superseded_selection_root_review'],
 'superseded_review_not_authority_for_new_admission':True,'historical_git_evidence':ref(O/'git-restoration-evidence.json'),'current_stat_census':ref(O/'current-stat-census.json'),'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'results.json'),'checked_files':checked,
 'tool_session':39652,'tool_terminal_exit_code':1,'complete_failure_tool_terminal_verified':True,'independent_checks_passed':32,'full_pass_payload_read_count':0,'retained_bootstrap_source_read_count':1,'retained_metadata_read_count':6,'stat_only_current_input_count':7570,'stat_only_current_total_bytes':1638318523,'current_stat_sizes_match_retained_census':True,'canonical_historical_helper_exact_git_restoration_verified':True,'colliding_new_source_retained':True,
 'historical_source_alias_context':{'original_path':restoration['restored_path'],'original_historical_sha256':restoration['restored_sha256'],'superseded_review_conflicting_sha256':restoration['preserved_new_source']['sha256'],'retained_conflicting_source':root['collision_source'],'scope':'Only the exact held580877... source can explain the superseded e0de historical checked-map entry. Physical current source remains f339...; no generic alias or current-source hash substitution is authorized.'},
 'actual_prepare_called':False,'actual_full_preparation_accepted':False,'gate_issued':False,'selected_payload_hashes_reverified':False,'current_process_absence_observed':False,'failed_runner_created_ordinary_proof_job':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'limitations':[
  'Zero denotes full selected-input pass reads. The failed runner retained a separate source bootstrap read and six source/request/review/binding metadata reads; those are explicitly accounted for.',
  'The failed transcript reports a byte-census mismatch, without printing the actual failed total. Root recorded1638321276 bytes; its2753-byte excess exactly matches8828 minus6075 for the authenticated collision. This review does not claim a fresh observation of the past census.',
  'Current lstat checks establish only regular-file type and size for the7570 selected leaves. No selected payload hash, full inode/ancestor identity, current process absence or ordinary-job global census was performed.',
  'Read-only Git resolves2c937305 and compares that historical named source byte-for-byte with the restored file. The root claim of one overwritten path across two recent commits was not independently replayed as a whole-repository audit.',
  'The original root selection e0de remains preserved and explicitly superseded for new admission. Future selection, capture source and actual preparation require fresh review; this packet has no successor references or self-dependent input closure.'
 ]}
target=C/(P+'boundary-preparation-v7-census-failure-independent-review-v1.json');write(target,record)
for p,h in checked.items():assert sha(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'checks_passed':32,'failure_accountability_review_passed':True,'actual_full_preparation_accepted':False,'full_port_complete':False}))
