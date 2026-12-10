"""Freeze source-only adapter successor; never call actual prepare/materialize or inspect a physical alias."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v3';OLD=E/'persistent-string-promotion-boundary-builder-source-v2'
CANDIDATE=C/'persistent-string-promotion-boundary-builder-source-candidate-v3.json'
def sha(b):return hashlib.sha256(b).hexdigest()
def checked(p,d=None):
 b=Path(p).read_bytes();assert len(b)<2**21
 if d is not None:assert sha(b)==d,str(p)
 return b
def ref(p):
 b=checked(p);return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
def save(p,v):
 with p.open('x') as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
controls={
 str(OLD/'materialize_boundary.py'):'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b',
 str(OLD/'BOUNDARY_DESIGN.md'):'da9930ebb0c0d765d7938d531eed58d9bc9ba1b7d0be10699c56c2681094066d',
 str(OLD/'manifest.json'):'b59a8b08e7ce26c045d3973fed10e7bd4cc19c258f9e9d26fc03e38331ba3da0',
 str(OLD/'freeze.json'):'06def9723a11f21cbc71d9ea6bc37192002b85e0f4555acf92e787e5cf3fd7da',
 str(C/'persistent-string-promotion-boundary-builder-source-candidate-v2.json'):'8093c541aa08789ab5f2df807facb6cbf3e25b203c6f632cb027c88bcf707297',
 str(C/'persistent-string-promotion-boundary-builder-root-source-review-v2.json'):'fe7e1ecd572da73752c0de3e979a9352560a27e901faf4503e472efcd3100a34',
 str(C/'persistent-string-promotion-boundary-builder-independent-source-review-v2.json'):'4e6fcdacc43fb9ba916c0c48378fa97e08930594b94763422e8185ca2e3cedfc',
 str(E/'launch-persistent-string-promotion-actual-v6.py'):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
 str(C/'hol_remaining100_snapshot_v2.py'):'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
 str(E/'persistent-string-promotion-boundary-selection-v2/attempt01/alias-counterexample-v1.json'):'dd900fec90d2fd087b419255c502ea0d2e8b75f2ff7abb42f8d39f4e6a772f0d',
}
for p,d in controls.items():checked(p,d)
for name,h in [('boundary-bindings.inert.json','63c72b82811b6ffaedbba9698281c6a633b9a2af713bc26a825cac2989d00a82'),('root-issuance.inert.json','3baff4321ddc336c42ab586cfb541419873d0906825977fe3f4f52c7b155f6a0')]:
 b=checked(OLD/name,h)
 with (P/name).open('xb') as f:f.write(b)
 controls[str(OLD/name)]=h
predecessor={'schema':'persistent_string_promotion_boundary_builder_v3_predecessor_v1',
 'source':ref(OLD/'materialize_boundary.py'),'manifest':ref(OLD/'manifest.json'),'freeze':ref(OLD/'freeze.json'),
 'source_candidate':ref(C/'persistent-string-promotion-boundary-builder-source-candidate-v2.json'),
 'historical_root_source_review':ref(C/'persistent-string-promotion-boundary-builder-root-source-review-v2.json'),
 'historical_independent_source_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v2.json'),
 'known_V2_alias_incompatibility':ref(P/'v2-alias-refusal.json'),'predecessor_files_modified':False,
 'old_source_clearance_is_not_claimed_to_resolve_new_alias_counterexample':True,'proof_acceptance':False,'full_port_complete':False}
save(P/'predecessor-source.json',predecessor)
source=checked(P/'materialize_boundary.py','723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f')
old=checked(OLD/'materialize_boundary.py',controls[str(OLD/'materialize_boundary.py')])
norm=lambda b:[ast.dump(n,include_attributes=False) for n in ast.parse(b).body if not(isinstance(n,ast.ClassDef) and n.name=='RetainedSnapshot')]
assert norm(source)==norm(old)
results=json.loads(checked(P/'alias-regression-results.json'));assert results['total']==164 and results['counts']=={'positive':70,'refusal':94}
refusal=json.loads(checked(P/'v2-alias-refusal.json','39fb61e9589f5a1a9bb19278a0b5f4749c2db8b6c8b6433dc61e8e51039e11f6'))
assert refusal['expected_refusal_reproduced'] is True
collection=json.loads(checked(P/'source-tool-collection.json'));assert len(collection['calls'])==3 and all(c['tool_result']['exit_code']==0 for c in collection['calls'])
assert [c['tool_result']['chunk_id'] for c in collection['calls']]==['c602ce','e02ec7','b2774c']
names=['materialize_boundary.py','retained-snapshot-v3.py.txt','build-v3.py','reproduce-v2-alias.py',
 'v2-alias-refusal.json','v2-refusal-tool-collection.json','test-alias-adapter.py','alias-regression-results.json',
 'source-tool-collection.json','BOUNDARY_DESIGN.md','materializer-v3-delta.diff','conservation.json',
 'boundary-bindings.inert.json','root-issuance.inert.json','predecessor-source.json','freeze-source.py']
pins=dict(controls)
for name in names:
 b=checked(P/name);pins[str(P/name)]=sha(b)
 if name.endswith('.py'):compile(ast.parse(b),str(P/name),'exec')
manifest={'schema':'persistent_string_promotion_boundary_builder_source_manifest_v3','source':ref(P/'materialize_boundary.py'),
 'checked_files':pins,'checked_file_count':len(pins),'explicit_source_and_counterexample_control_files_only':True,
 'source_dependency_map_unchanged_from_V2':True,'only_changed_top_level_definition':'RetainedSnapshot',
 'all_other29_definitions_and_module_AST_conserved':True,
 'author_metadata_checks_recorded_separately_in':ref(P/'v2-alias-refusal.json'),
 'metadata_reference_maps_dereferenced_during_freeze':False,'regression_case_count':164,
 'expected_V2_refusal_reproduced':True,'failed_unexpected_source_attempts':0,
 'actual_boundary_validated':False,'actual_binary_or_alias_opened':False,'actual_prepare_or_gate_executed':False,
 'source_review_authority_granted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_boundary_builder_source_freeze_v3','source':ref(P/'materialize_boundary.py'),
 'manifest':ref(P/'manifest.json'),'regression_case_count':164,'expected_V2_refusal':ref(P/'v2-alias-refusal.json'),
 'actual_templates_inert':True,'actual_boundary_validated':False,'actual_prepare_or_gate_executed':False,
 'source_review_authority_granted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
candidate={'schema':'persistent_string_promotion_boundary_builder_source_candidate_v3','source':ref(P/'materialize_boundary.py'),
 'contract':ref(P/'BOUNDARY_DESIGN.md'),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),
 'boundary_bindings':ref(P/'boundary-bindings.inert.json'),'root_issuance':ref(P/'root-issuance.inert.json'),
 'predecessor_source':predecessor['source'],'expected_V2_refusal':ref(P/'v2-alias-refusal.json'),
 'only_changed_top_level_definition':'RetainedSnapshot','regression_case_count':164,
 'independent_source_review':None,'root_source_review':None,'actual_boundary_bindings':None,'actual_gate':None,
 'actual_guard_result':None,'actual_dispatch':None,'physical_alias_observation':None,
 'ready':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(CANDIDATE,candidate)
for p,d in pins.items():checked(p,d)
print(json.dumps({'candidate':ref(CANDIDATE),'source':ref(P/'materialize_boundary.py'),'manifest':ref(P/'manifest.json'),
 'freeze':ref(P/'freeze.json'),'checked_file_count':len(pins),'regression_case_count':164,
 'actual_prepare_or_gate_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
