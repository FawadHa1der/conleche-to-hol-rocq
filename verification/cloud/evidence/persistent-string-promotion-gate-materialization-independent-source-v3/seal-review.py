"""Freeze the independently checked writer V3 source packet, without runtime authority."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
H=E/'persistent-string-promotion-gate-materialization-source-v3'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'results.json').read_text());tr=json.loads((O/'review-attempt02-tool-return.json').read_text())
assert d['checks_passed']==170 and d['source_review_passed']is True and d['blocking_findings']==[]
assert tr['tool_result']['chunk_id']=='b00b98'and tr['tool_result']['exit_code']==0 and 'session_id'not in tr['tool_result']
assert json.loads(tr['tool_result']['output'])=={'checks_passed':170,'checked_files':37,'source_review_passed':True,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert sha(p)==h and Path(p).is_relative_to(C)and Path(p).stat().st_size<=16*2**20
binding={'schema':'promotion_gate_writer_v3_selected_acceptance_contract_binding_v1','source':ref(H/'materialize.py'),'historical_acceptance_contract':ref(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v5.json'),'prior_selected_contract':ref(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json'),'selected_acceptance_contract':ref(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json'),'changed_contract_fields':['future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'],'scope':'Source-only routing binding: future acceptance and prepared outputs use V6; successful preparation terminal collection uses V7. Historical frozen source contracts are preserved. No actual acceptance record or runtime map is read or issued.','actual_record_issued':False,'actual_preparation_accepted':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'acceptance-contract-binding.json',binding)
for name in ('results.json','review-attempt02-tool-return.json','seal-review.py','acceptance-contract-binding.json'):checked[str(O/name)]=sha(O/name)
assert len(checked)==41
manifest={'schema':'promotion_gate_writer_v3_independent_source_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['review-source.py','review-source-v2.py','review-attempt01-tool-return.json','review-attempt02-tool-return.json','results.json','acceptance-contract-binding.json','seal-review.py'],'scope':'Finite source and review metadata under verification/cloud; no runtime payload maps followed.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'manifest.json',manifest)
freeze={'schema':'promotion_gate_writer_v3_independent_source_freeze_v1','manifest':ref(O/'manifest.json'),'details':ref(O/'results.json'),'checks_passed':170,'author_checks_bound_not_rerun':112,'source_review_passed':True,'actual_payload_or_runtime_metadata_read':False,'actual_prepare_scan_materialize_or_gate_called':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=sha(O/'manifest.json');checked[str(O/'freeze.json')]=sha(O/'freeze.json')
record={
 'schema':'persistent_string_promotion_gate_materialization_independent_source_review_v3','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Fourteen fixed assignments only; all32 definitions and remaining module AST preserved from V2. Finite source/metadata authentication, concrete finalized MAT6 root/peer bindings, exact writer/guard handoffs, current V7 acceptance routing, and AST-selected pure fictional typed predicates. No production entrypoint or physical operation.',
 'source':ref(H/'materialize.py'),'source_generation':ref(H/'source-generation.json'),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),'command_template':ref(H/'command-template.json'),'terminal_contract':ref(H/'terminal-collection-contract.json'),'guard_command_template':ref(H/'guard-command-template.json'),
 'acceptance_contract_binding':ref(O/'acceptance-contract-binding.json'),'selected_acceptance_contract':binding['selected_acceptance_contract'],'historical_acceptance_contract':binding['historical_acceptance_contract'],
 'materializer_source':ref(E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py'),'materializer_root_source_review':ref(C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json'),'materializer_peer_source_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json'),
 'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'results.json'),'independent_tool_return':{'chunk_id':'b00b98','exit_code':0},
 'checked_files':checked,'author_files_rehashed':27,'shared_independent_checks':170,'author_checks_bound_not_rerun':112,'source_review_passed':True,'blocking_findings':[],
 'verification':{'changed_assignments':14,'changed_functions':[],'unchanged_definitions':32,'both_complete_physical_passes_and_final_identity_checks_conserved':True,'complete_closed_map_history_and_late_issuance_predicates_conserved':True,'exact_loader_to_main_source_and_request_digest_flow_verified':True,'full_prepare_and_materialize_calls_conserved':True,'full11_terminal_contract_unchanged_except_two_output_paths':True,'per_poll_local_timestamps_remain_required':True,'guard_template_byte_identical_to_reviewed_V11':True,'selected_acceptance_contract_exact_four_path_changes':True,'primitive_bool_int_float_rejection_checked':True,'runtime_metadata_maps_followed':False},
 'actual_payload_or_runtime_metadata_read':False,'actual_prepare_scan_materialize_or_gate_called':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'limitations':[
  'All checked_files are finite source or JSON review metadata under verification/cloud, each at most16MiB. Neither embedded runtime maps nor actual capture, scan, preparation, boundary, gate or proof payloads were read.',
  'The source author112 checks are authenticated retained evidence, not rerun. This review independently executes170 conservation, metadata and selected pure fictional checks; the physical reader, writer main, materializer loader, full prepare/materialize and output functions are excluded.',
  'The original independent attempt881ee4 failed only an overly literal loader spelling assertion: p was already a string; the exact loader uses sys.argv=[p,*sys.argv[3:]]. Its script and complete return are preserved. Additive successor b00b98 passed.',
  'The author freeze and historical unresolved parameter/interface documents remain unchanged. Current V7 acceptance selection is explicit source metadata only; future actual acceptance, complete terminal evidence, fresh absence, independent actual boundary review and root issuance remain required.',
  'A read-only child independently checked handoff, version routing and MAT review joins and reported no blocker. Its advisory observations do not contribute additional retained test counts or substitute for this review packet.'
 ]}
target=C/'persistent-string-promotion-gate-materialization-independent-source-review-v3.json';write(target,record)
for p,h in checked.items():assert sha(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'checks_passed':170,'source_review_passed':True,'full_port_complete':False}))
