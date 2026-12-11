"""Seal the finite capture/acceptance/issuer source review without runtime authority."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
H=E/'persistent-string-promotion-boundary-preparation-source-v6';A=H/'acceptance';I=E/'persistent-string-promotion-boundary-preparation-root-launch-v7'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'final-results.json').read_text());t=json.loads((O/'final-tool-return.json').read_text());scaffold=json.loads((O/'scaffold-results.json').read_text())
assert d['checks_passed']==63 and scaffold['checks_passed']==128 and d['source_review_passed']is True and d['blocking_findings']==[]
assert t['tool_result']['chunk_id']=='a9e490'and t['tool_result']['exit_code']==0 and 'session_id'not in t['tool_result']
assert json.loads(t['tool_result']['output'])=={'checks_passed':63,'scaffold_checks_bound':128,'checked_files':60,'source_review_passed':True,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert sha(p)==h and Path(p).is_relative_to(C)and Path(p).stat().st_size<=16*2**20
for name in ('final-results.json','final-tool-return.json','seal-review.py'):checked[str(O/name)]=sha(O/name)
assert len(checked)==63
manifest={'schema':'promotion_capture_v6_independent_source_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['review-scaffold.py','scaffold-results.json','scaffold-tool-return.json','review-final.py','final-results.json','final-tool-return.json','seal-review.py'],'scope':'Finite source/JSON metadata under verification/cloud, each at most16MiB; no selected payload map traversed.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'manifest.json',manifest)
freeze={'schema':'promotion_capture_v6_independent_source_freeze_v1','manifest':ref(O/'manifest.json'),'final_checks':ref(O/'final-results.json'),'scaffold_checks':ref(O/'scaffold-results.json'),'independent_checks_passed':191,'source_review_passed':True,'actual_capture_or_acceptance_or_request_issued':False,'binding_input_payloads_read_or_statted':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=sha(O/'manifest.json');checked[str(O/'freeze.json')]=sha(O/'freeze.json')
candidate=json.loads((C/'persistent-string-promotion-boundary-preparation-source-candidate-v6.json').read_text())
record={
 'schema':'persistent_string_promotion_boundary_preparation_independent_source_review_v6','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Narrow capture V6 source plus acceptance companion and inert request issuer. All25 capture definitions/remaining AST conserved with13 global changes; acceptance all4 definitions conserved with27 exact literal changes; issuer both definitions conserved with6 generation-path literal changes. Source and bounded selection metadata only.',
 'candidate':ref(C/'persistent-string-promotion-boundary-preparation-source-candidate-v6.json'),'source':ref(H/'prepare.py'),'acceptance_helper':ref(A/'confirm-preparation.candidate.py'),'request_issuer_source':ref(I/'issue-request.py'),'request_issuer_derivation':ref(I/'issue-source-derivation.json'),
 'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),'command_template':ref(H/'command-template.json'),'root_request_template':ref(H/'root-request-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'acceptance_contract':candidate['acceptance_contract'],
 'externally_declared_binding':candidate['binding'],'selection_root_review':candidate['selection_root_review'],'declared_input_count':7570,'declared_input_bytes':1638318523,
 'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'final-results.json'),'scaffold_checks':ref(O/'scaffold-results.json'),'checked_files':checked,'source_review_passed':True,'blocking_findings':[],
 'verification':{'author_source_metadata_files_rehashed':41,'independent_scaffold_checks':128,'independent_final_source_checks':63,'independent_total_checks':191,'author_fictional_cases_bound_not_rerun':101,'unchanged_capture_definitions':25,'capture_changed_assignments':13,'unchanged_acceptance_definitions':4,'acceptance_closed_literal_changes':27,'unchanged_issuer_definitions':2,'issuer_path_literal_changes':6,'nineargv_source_SHA_duplicated_at6_and7':True,'exact_buffer_loader_unchanged':True,'strict_full_terminal_validator_unchanged':True,'per_poll_recorded_utc_remains_required':True,'typed_bool_int_float_rejection_checked':True,'all8192_256MiB_2GiB_caps_unchanged':True,'both_complete_passes_and_final_identity_census_unchanged':True,'whole_production_prepare_and_seven_tuple_contract_unchanged':True,'exact_seven_jobs_six_positive_sessions_one_null_job':True,'all_selected_sources_and_review_descriptors_concrete':True,'future_actual_request_collection_outcome_hashes_unissued':True},
 'binding_metadata_read':True,'binding_input_payloads_read_or_statted':False,'runtime_maps_followed':False,'actual_capture_or_prepare_executed':False,'actual_acceptance_helper_executed':False,'actual_request_issuer_executed':False,'actual_process_resource_or_toolchain_calls':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'limitations':[
  'Binding and selected-history JSON were read as bounded metadata; selected payloads were neither opened nor statted. 7570 inputs and1638318523 bytes are exact root-reviewed declarations, not an independent physical census. Nested root/peer checked maps were not followed.',
  'Only pure generator definitions, tiny fictional fixtures, static capture assignments and specifically selected pure acceptance assertions were executed. Capture, acceptance helper and request issuer entrypoints were never imported or called; source candidates were parsed only.',
  'The source-author51 capture and50 acceptance cases are bound as retained evidence rather than rerun. All four additive source dispatch wrappers and their exact raw returns are authenticated; historical pending parameter and scaffold documents remain unchanged.',
  'Acceptance helper candidate remains source evidence at its frozen candidate path; this review does not install it or issue actual acceptance. Fresh capture terminal collection, both physical passes, actual acceptance, fresh absence, later independent boundary review and root issuance remain required.',
  'Source clearance grants no capture scheduling, gate, compiler, proof or full-port authority. All workspace writers must remain quiescent during any later physical capture.'
 ]}
target=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v6.json';write(target,record)
for p,h in checked.items():assert sha(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'independent_checks_passed':191,'source_review_passed':True,'full_port_complete':False}))
