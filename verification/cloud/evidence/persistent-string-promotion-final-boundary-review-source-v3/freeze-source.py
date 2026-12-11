"""Finite source sealing; declared actual runtime controls remain externally bound."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v3';OLD=E/'persistent-string-promotion-final-boundary-review-source-v2'
def put(p,v):
 b=(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names='build-source.py build-source.before-capture-retry.py held-draft-preservation.json retry-builder-adaptation.json source-clearances.json source-generation.json review.py driver-delta.diff conservation.json command-template.json capsule-template.json terminal-collection-contract.json CONTRACT.json writer-closure-requirements.json build.stdout.json build.stderr.txt build-tool-collection.json prepare-fixtures.py fixture-adaptation.json routing-results.json prepare-fixtures.stdout.json prepare-fixtures.stderr.txt prepare-fixtures-tool-collection.json test-fictional.py test-lifecycle.py fixture-results.json lifecycle-results.json fictional.stdout.json fictional.stderr.txt fictional-tool-collection.json lifecycle.stdout.json lifecycle.stderr.txt lifecycle-tool-collection.json freeze-source.py'.split()
contract=json.loads((H/'CONTRACT.json').read_bytes());writer=json.loads((H/'writer-closure-requirements.json').read_bytes());gen=json.loads((H/'source-generation.json').read_bytes());cons=json.loads((H/'conservation.json').read_bytes())
extra={**contract['fixed_source_dependencies'],**contract['explicit_bootstrap_source_pins'],**contract['source_control_pins_rehashed_without_reference_map_dereference'],**writer['fixed_source_control_pins']}
extra[str(E/'persistent-string-promotion-gate-materialization-acceptance-contract-binding-v2.json')]='e7058af2298c23bd155c51b48fef6bf7fab27951725acffe9e67890b9736f5da'
paths=list(dict.fromkeys([H/n for n in names]+[OLD/n for n in ('review.py','command-template.json','capsule-template.json','terminal-collection-contract.json','CONTRACT.json','test-fictional.py','test-lifecycle.py')]+[Path(p)for p in extra]))
pins={str(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in paths}
for p,d in extra.items():assert pins[p]==d,p
assert len(cons['changed_assignments'])==8 and len(cons['unchanged_definitions'])==22 and cons['other_module_AST_identical']is True
fictional=json.loads((H/'fixture-results.json').read_bytes());life=json.loads((H/'lifecycle-results.json').read_bytes());routing=json.loads((H/'routing-results.json').read_bytes())
assert fictional['passed']==57 and life['passed']==15 and routing['total']==6
manifest=put(H/'manifest.json',{'schema':'persistent_string_promotion_final_boundary_review_source_manifest_v3','checked_files':pins,'file_count':len(pins),'declared_historical_runtime_controls_not_opened':contract['historical_control_pins_not_opened_as_source_author'],'required_writer_root_context_bound_without_dereference':writer['required_writer_root_checked_files'],'actual_inputs_read':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'freeze.json',{'schema':'persistent_string_promotion_final_boundary_review_source_freeze_v3','manifest':manifest,'source':gen['source'],'eight_assignment_changes_only':True,'all_twenty_two_definitions_and_other_AST_unchanged':True,'fictional_protocol_checks':57,'mocked_lifecycle_checks':15,'pure_loader_routing_checks':6,'full_actual_review_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=put(C/'persistent-string-promotion-final-boundary-review-source-candidate-v3.json',{'schema':'persistent_string_promotion_final_boundary_review_source_candidate_v3','source':gen['source'],'manifest':manifest,'freeze':freeze,'templates':gen['templates'],'contract':{'path':str(H/'CONTRACT.json'),'sha256':pins[str(H/'CONTRACT.json')]},'source_only':True,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':gen['source'],'source_control_files':len(pins)},sort_keys=True))
