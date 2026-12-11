"""Seal only the finite independent V6 final-source review packet."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
H=E/'persistent-string-promotion-boundary-builder-source-v6'
I=E/'persistent-string-promotion-recovery-gate-source-v11/integration01-independent-review-v1'
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p):return {'path':str(p),'sha256':digest(p)}
def write(p,d):
 with Path(p).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
d=json.loads((O/'results.json').read_text());tool=json.loads((O/'audit-tool-return.json').read_text())
assert d['checks_passed']==26 and d['source_review_passed']is True and d['blocking_findings']==[]
assert tool['tool_result']['chunk_id']=='d30a4e' and tool['tool_result']['exit_code']==0 and 'session_id'not in tool['tool_result']
assert json.loads(tool['tool_result']['output'])=={'checks_passed':26,'checked_files':34,'identical_definitions':31,'source_review_passed':True,'full_port_complete':False}
checked=dict(d['checked_files'])
for p,h in checked.items():assert digest(p)==h,(p,h)
for name in ('results.json','audit-tool-return.json','seal-review.py'):checked[str(O/name)]=digest(O/name)
assert len(checked)==37
manifest={'schema':'promotion_boundary_materializer_v6_independent_final_source_manifest_v1','checked_files':checked,'file_count':len(checked),'owned_files':['audit-final.py','results.json','audit-tool-return.json','seal-review.py'],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'manifest.json',manifest)
freeze={'schema':'promotion_boundary_materializer_v6_independent_final_source_freeze_v1','manifest':ref(O/'manifest.json'),'checks':ref(O/'results.json'),'independent_narrow_checks_passed':26,'source_review_passed':True,'actual_prepare_or_materialize_called':False,'actual_gate_created':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'freeze.json',freeze)
checked[str(O/'manifest.json')]=digest(O/'manifest.json');checked[str(O/'freeze.json')]=digest(O/'freeze.json')
record={
 'schema':'persistent_string_promotion_boundary_builder_independent_source_review_v6',
 'reviewer':'gen5_actual_peer_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Narrow finalization of the independently reviewed inert V6 draft. Only its two V11 source-review hashes were filled. The earlier 21 materializer/interface checks and combined V11 source clearances are bound as historical evidence, not rerun or retroactively upgraded.',
 'candidate':ref(C/'persistent-string-promotion-recovery-source-candidate-v11.json'),
 'source':ref(H/'materialize_boundary.py'),'frozen_draft':ref(H/'materialize_boundary.draft.py'),
 'source_root':ref(C/'persistent-string-promotion-recovery-root-source-review-v11.json'),
 'source_peer':ref(C/'persistent-string-promotion-recovery-independent-source-review-v11.json'),
 'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'contract':ref(H/'CONTRACT.md'),
 'finalizer':ref(H/'finalize-source.py'),'source_finalization':ref(H/'source-finalization.json'),
 'finalization_command':ref(H/'finalize-command-request.json'),'finalization_tool_return':ref(H/'finalize-tool-return.json'),
 'prior_materializer_review':ref(I/'materializer-template-review.json'),
 'independent_manifest':ref(O/'manifest.json'),'independent_freeze':ref(O/'freeze.json'),'details':ref(O/'results.json'),
 'checked_files':checked,'source_review_passed':True,'blocking_findings':[],
 'verification':{'all_bytes_outside_sources_assignment_unchanged':True,'all_other_module_ast_unchanged':True,'author_source_files_rehashed':20,'exact_source_selector_reproduced_byte_identically':True,'frozen_draft_unchanged':True,'identical_function_class_definitions':31,'independent_narrow_checks_passed':26,'only_changed_source_refs':['source_root','source_peer'],'prior_materializer_checks_bound_not_rerun':21,'finalizer_terminal_chunk':'eb3c40','finalizer_terminal_exit_code':0},
 'actual_inputs_opened':False,'actual_prepare_or_materialize_called':False,'actual_gate_created':False,'runtime_metadata_maps_followed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,
 'limitations':[
 'The exact root and peer source-review metadata were authenticated, but their 893-entry and 889-entry maps were not followed. Only the draft and five selected current source bindings were joined; the finite 20-file author source packet was rehashed.',
 'The author inert draft/freeze and prior combined independent review remain immutable historical records. Their unresolved-pin and finalized-source-false claims are not upgraded by this new final-source review.',
 'The candidate field identifies the frozen combined V11 source candidate; this packet creates no new launcher, runtime candidate, boundary, gate or scheduling authority.',
 'No actual payload/archive/process/resource/job/compiler/Git operation, current runtime identity observation, prepare or materialize call was performed. Fresh actual boundary capture and validation, independent actual review and root issuance remain separate requirements.'
 ]}
target=C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json';write(target,record)
for p,h in checked.items():assert digest(p)==h
print(json.dumps({'review':ref(target),'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'checked_files':len(checked),'independent_narrow_checks_passed':26,'source_review_passed':True,'full_port_complete':False}))
