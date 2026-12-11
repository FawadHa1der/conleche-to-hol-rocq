"""Freeze narrow capture V7 retry source review without admission or actual acceptance."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-preparation-source-v7';A=H/'acceptance';I=E/'persistent-string-promotion-boundary-preparation-root-launch-v8';O=Path(__file__).parent
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'results.json').read_text());t=json.loads((O/'review-attempt02-tool-return.json').read_text());assert d['checks_passed']==110 and d['source_review_passed']is True and d['blocking_findings']==[]
assert t['tool_result']['chunk_id']=='5c5e80'and t['tool_result']['exit_code']==0 and 'session_id'not in t['tool_result']
assert json.loads(t['tool_result']['output'])=={'checks_passed':110,'checked_files':73,'source_review_passed':True,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert sha(p)==h and Path(p).is_relative_to(C)and Path(p).stat().st_size<=16*2**20
for name in ('results.json','review-attempt02-tool-return.json','seal-review.py'):checked[str(O/name)]=sha(O/name)
assert len(checked)==76
manifest={'schema':'promotion_capture_v7_independent_source_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['review-source.py','review-source-v2.py','review-attempt01-tool-return.json','review-attempt02-tool-return.json','results.json','seal-review.py'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};write(O/'manifest.json',manifest)
freeze={'schema':'promotion_capture_v7_independent_source_freeze_v1','manifest':ref(O/'manifest.json'),'details':ref(O/'results.json'),'independent_checks_passed':110,'source_review_passed':True,'actual_capture_or_acceptance_or_request_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False};write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=sha(O/'manifest.json');checked[str(O/'freeze.json')]=sha(O/'freeze.json')
candidatepath=C/'persistent-string-promotion-boundary-preparation-source-candidate-v7.json';candidate=json.loads(candidatepath.read_text())
app_rootpath=C/'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json';app_root=json.loads(app_rootpath.read_text())
record={
 'schema':'persistent_string_promotion_boundary_preparation_independent_source_review_v7','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],
 'scope':'Narrow retry source successor of frozen capture V6: all25 capture definitions and remaining AST conserved with8 changed globals; acceptance all4 definitions conserved with21 exact literals; request issuer all2 definitions conserved with5 path literals. New selection and V8 applicability are bounded metadata evidence only.',
 'candidate':ref(candidatepath),'source':ref(H/'prepare.py'),'acceptance_helper':ref(A/'confirm-preparation.candidate.py'),'request_issuer_source':ref(I/'issue-request.py'),'request_issuer_generation':ref(H/'issuer-generation.json'),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),'command_template':ref(H/'command-template.json'),'root_request_template':ref(H/'root-request-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'acceptance_contract':candidate['acceptance_contract'],
 'externally_declared_binding':candidate['binding'],'selection_root_review':candidate['selection_root_review'],'declared_input_count':7719,'declared_input_bytes':1666193488,
 'source_applicability_author_record':app_root['author_record'],'source_applicability_independent_review':app_root['independent_review'],'source_applicability_root_review':ref(app_rootpath),'historical_acceptance_contract':app_root['historical_acceptance_contract'],'selected_acceptance_contract':app_root['selected_acceptance_contract'],'frozen_review_current_acceptance_contract_fields_are_historical_V7':True,'future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance':True,
 'prior_source_review':ref(C/'persistent-string-promotion-boundary-preparation-independent-source-review-v6.json'),'failure_accountability':ref(C/'persistent-string-promotion-boundary-preparation-v7-census-failure-independent-review-v1.json'),
 'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'results.json'),'checked_files':checked,'independent_checks_passed':110,'author_cases_bound_not_rerun':102,
 'verification':{'author_source_files_rehashed':60,'unchanged_capture_definitions':25,'capture_changed_assignments':8,'unchanged_acceptance_definitions':4,'acceptance_closed_literal_changes':21,'unchanged_issuer_definitions':2,'issuer_path_literal_changes':5,'prior191_capture_checks_bound_not_rerun':True,'prior69_applicability_checks_bound_not_rerun':True,'exact9argv_loader_and_duplicate_source_handoff':True,'strict_timed_full_terminal_contract_unchanged':True,'MAT6_and_bindings6_unchanged':True,'existing_identity_caps_and_full_passes_unchanged':True,'actual_acceptanceV6_path_unchanged':True,'seven_jobs_six_positive_sessions_and_null_job_unchanged':True,'new_routing_and_primitive_census_refusals_checked':True},
 'binding_metadata_read':True,'binding_input_payloads_read_or_statted':False,'runtime_maps_followed':False,'actual_capture_or_prepare_executed':False,'actual_acceptance_helper_executed':False,'actual_request_issuer_executed':False,'actual_process_resource_or_toolchain_calls':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'preserved_review_failure':{'tool_chunk':'d7b0e8','exit_code':1,'cause':'Initial checker assumed the prior issuer derivation filename under root launch. The frozen new packet uses H7/issuer-generation.json and request_issued. Original checker and raw return remain unchanged; additive successor5c5e80 passed.','production_source_unchanged':True},
 'limitations':[
  'All78 checked files are bounded source or JSON metadata under verification/cloud. New binding7719 entries and1666193488 bytes are exact root-reviewed declarations; selected payload contents and stat identities were not reread, and nested root/peer maps were not followed.',
  'Only generator pure functions and static capture assignments executed with small in-memory successor fixtures. Capture, acceptance helper, issuer, process collector, resource observation and proof entrypoints never ran.',
  'Prior capture191 and applicability69 checks remain bound historical evidence. The source author52 capture and50 acceptance cases were authenticated with exact command/return records rather than rerun.',
  'The failed capture39652 and corrected source restoration remain preserved. New selection b31 explicitly supersedes e0de; this source review does not grant successful preparation or claim current process absence.',
  'Selected V8 applicability author923b, independentf7f1 and rootc8df are explicit controls. Future driver/root-review/capsule closure must bind all three; frozen writer/collector V7 contract fields are not rewritten.',
  'Fresh root source clearance, unused request/output generations, all-writer quiescence and independently retained actual capture/acceptance evidence remain required before any later proof admission.'
 ]}
target=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v7.json';write(target,record)
for p,h in checked.items():assert sha(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'checks_passed':110,'source_review_passed':True,'full_port_complete':False}))
