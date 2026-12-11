"""Seal explicit V8 contract applicability, without changing historical source reviews."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-capture-v8-source-applicability-v1';O=Path(__file__).parent
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'results.json').read_text());t=json.loads((O/'review-tool-return.json').read_text());assert d['checks_passed']==69 and d['source_applicability_review_passed']is True and d['blocking_findings']==[]
assert t['tool_result']['chunk_id']=='808e80'and t['tool_result']['exit_code']==0 and 'session_id'not in t['tool_result']
assert json.loads(t['tool_result']['output'])=={'checks_passed':69,'checked_files':15,'source_applicability_review_passed':True,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert sha(p)==h and Path(p).is_relative_to(C)and Path(p).stat().st_size<=16*2**20
for name in ('results.json','review-tool-return.json','seal-review.py'):checked[str(O/name)]=sha(O/name)
assert len(checked)==18
manifest={'schema':'promotion_capture_v8_independent_source_applicability_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['review-applicability.py','results.json','review-tool-return.json','seal-review.py'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};write(O/'manifest.json',manifest)
freeze={'schema':'promotion_capture_v8_independent_source_applicability_freeze_v1','manifest':ref(O/'manifest.json'),'details':ref(O/'results.json'),'checks_passed':69,'source_applicability_review_passed':True,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False};write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=sha(O/'manifest.json');checked[str(O/'freeze.json')]=sha(O/'freeze.json')
a=json.loads((H/'source-applicability.json').read_text())
record={
 'schema':'persistent_string_promotion_capture_v8_source_applicability_independent_review_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_applicability_review_passed':True,'blocking_findings':[],
 'scope':'Narrow compatibility of unchanged writer V3 and collector V5 pure predicates with the explicit V8 preparation collection contract. Post V6 is authenticated as unchanged ancillary source. Frozen root-review V7 selection fields remain historical; this additive review never reinterprets or edits them.',
 'source_applicability_record':ref(H/'source-applicability.json'),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'historical_acceptance_contract':a['historical_acceptance_contract'],'selected_acceptance_contract':a['selected_acceptance_contract'],'changed_contract_fields':['tool_terminal_collection_path'],'sources':a['sources'],'immutable_root_source_reviews':a['immutable_root_source_reviews'],
 'frozen_review_current_acceptance_contract_fields_are_historical_V7':True,'operational_sources_consume_external_contract_selection_field':False,'future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance':True,'root_source_applicability_clearance_pending':True,
 'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'results.json'),'checked_files':checked,'independent_checks_passed':69,'author_checks_bound_not_rerun':60,
 'real_pure_predicates_checked':['writer.source_review','writer.validate_attestations','collector.validate_activation'],'owned_fictional_V8_fixtures_accepted':True,'mismatched_source_refs_attestations_history_collections_and_activation_rejected':True,'primitive_bool_int_float_rejection_checked':True,'collector120_second_freshness_unchanged':True,
 'actual_acceptance_record_issued':False,'actual_capture_or_scan_or_gate_or_proof_executed':False,'runtime_input_map_read':False,'source_entrypoints_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'limitations':[
  'Only the collection path changes from root-launch V7 to V8. Acceptance record path V6, prepared/history V6 paths, V2 acceptance schema and all field sets remain unchanged.',
  'The real runtime predicates intentionally do not consume current_acceptance_contract. Their compatibility does not select the external contract automatically; future driver/root-review/capsule closure must pin the exact author applicability record, this independent review and a root applicability clearance.',
  'The author packet pending-review claims and frozen writer8ade/collectorf290 root current_acceptance_contract fields remain immutable historical V7 metadata. This new record does not upgrade them in place.',
  'All20 checked files are bounded source or review metadata under verification/cloud. Nested runtime maps, actual acceptance/capture artifacts, proof payloads, process state and resources were not read. No production entrypoint, absence collector, gate writer or post runtime was executed.',
  'Post7c811/root36927 were authenticated and statically inspected only. Positive actual capture, acceptance, process absence, boundary audit, root issuance and proof completion remain separate requirements.'
 ]}
target=C/'persistent-string-promotion-capture-v8-source-applicability-independent-review-v1.json';write(target,record)
for p,h in checked.items():assert sha(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'checks_passed':69,'source_applicability_review_passed':True,'full_port_complete':False}))
