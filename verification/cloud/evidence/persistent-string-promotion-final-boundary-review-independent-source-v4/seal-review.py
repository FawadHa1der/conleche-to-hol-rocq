#!/usr/bin/env python3
"""Seal the completed independent source review, never runtime authority."""
import datetime,hashlib,json,pathlib,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-source-v4';O=E/'persistent-string-promotion-final-boundary-review-independent-source-v4'
OUT=C/'persistent-string-promotion-final-boundary-review-independent-source-review-v4.json'
checked={};sizes={}
def encode(j):return (json.dumps(j,sort_keys=True,indent=2)+'\n').encode()
def add(p,expected=None):
 p=pathlib.Path(p);s=p.lstat()
 assert p.is_relative_to(C)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024**2
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 assert expected is None or d==expected
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):p.open('xb').write(encode(j));add(p)
result=json.loads(add(O/'results.json','a51283e952b0c9e331e9034a26ffc652b4869e7d7e87cb427954ff21e8428326'))
assert result['checks_passed']==698 and result['full_port_complete']is False
for p,d in result['checked_files'].items():add(p,d)
for p in sorted(O.iterdir()):
 if p.is_file():add(p)
run=json.loads(add(O/'review-tool-return.json'));assert run['tool']=='exec_command'and run['tool_result']['chunk_id']=='599d73'and run['tool_result']['exit_code']==0
assert json.loads(run['tool_result']['output'])['results_sha256']==checked[str(O/'results.json')]
FALSE={'execution_authorization':False,'compiler_launch_authorized':False,'actual_boundary_review_passed':False,'actual_full_preparation_accepted':False,'current_process_absence_observed':False,'ordinary_proof_or_audit_command_job_created':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
review={'schema':'persistent_string_promotion_final_boundary_review_independent_source_review_v4','issuer':'independent','reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],
 'source':result['source'],'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'source_contract':ref(H/'CONTRACT.json'),'checked_files':dict(sorted(checked.items())),
 'checks_passed':698,'all22_definitions_byte_identical':True,'changed_globals':result['changed_globals'],'remaining_module_ast_unchanged':True,'command_argv_count':9,'unchanged_loader_bytes':2394,'capsule_template_field_count':20,'future_actual_contract_anchors_remain_null':True,
 'selected_source_applicability':result['selected_source_applicability'],
 'required_writer_root_checked_files_for_future_root_clearance':result['writer_root_checked_files_required_in_future_root_review'],
 'required_applicability_root_checked_files_for_future_root_clearance':result['applicability_root_checked_files_required_in_future_root_review'],
 'future_closure_requirement':'Root driver source clearance must include the exact writer root 46-file checked map, the V8 applicability author/independent/root descriptors and the applicability root 22-file checked map. A later actual capsule must bind every pin in that root clearance. This source review supplies no capsule or execution authority.',
 'historical_contract_policy':'Immutable writer and collector root review current_acceptance_contract fields remain historical V7. The explicit additive applicability closure selects V8; it changes only tool_terminal_collection_path.',
 'validation':{'independent_checks':ref(O/'results.json'),'exact_review_tool_return':ref(O/'review-tool-return.json'),'author_checks_authenticated_not_rerun':259,'real_selected_pure_predicates':['source_clearance','capsule_pins','verify_preparation_acceptance','integer'],'fixtures':'Owned in-memory fictional records and selected exact utility definitions only; no production entrypoint invoked.'},
 'limitations':['Finite source/metadata review only; no physical payload reads, full prepare, capture, process scan, runtime driver invocation, compiler, ordinary proof job, or actual boundary acceptance.','The writer nested context map is authenticated as a root-closure obligation here; parent root independently rehashes those bounded files before its clearance.','Historical initial generator failure 827f83 is retained unchanged; corrected source and successful generation are separately pinned.','Initial read-only probe d5a74f failed on a directory; its exact raw return was not retained before compaction. The explicit limitation note is pinned; no raw receipt or timestamp has been reconstructed.'],
 'scope':result['scope'],**FALSE}
save(OUT,review)
manifest={'schema':'persistent_string_promotion_final_boundary_review_independent_source_manifest_v4','checked_files':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'review':ref(OUT),**FALSE}
save(O/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_final_boundary_review_independent_source_freeze_v4','manifest':ref(O/'manifest.json'),'review':ref(OUT),'source':result['source'],'checks_passed':698,'source_review_passed':True,'blocking_findings':[],**FALSE}
save(O/'freeze.json',freeze)
print(json.dumps({'review':ref(OUT),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_file_count':len(review['checked_files']),'checks_passed':698,'full_port_complete':False},sort_keys=True))
