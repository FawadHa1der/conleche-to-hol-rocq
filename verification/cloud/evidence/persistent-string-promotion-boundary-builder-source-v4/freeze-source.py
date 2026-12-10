"""Freeze finite V4 source controls only; no actual input maps are dereferenced."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-boundary-builder-source-v4';OLD=E/'persistent-string-promotion-boundary-builder-source-v3'
def sha(b):return hashlib.sha256(b).hexdigest()
def checked(p,h=None):
 b=Path(p).read_bytes();assert len(b)<2**21
 if h is not None:assert sha(b)==h,str(p)
 return b
def ref(p):
 b=checked(p);return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
def save(p,value):
 with p.open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
conservation=json.loads(checked(P/'conservation.json'));source=checked(P/'materialize_boundary.py',conservation['successor']['sha256'])
controls={
 str(OLD/'materialize_boundary.py'):'723bfaff98e69a26868b438e960b925df6a47ed51a9cb2a2d91befb5a963ab4f',
 str(OLD/'manifest.json'):'ed04509beb20fe15909f68d13e3b07327038a0460e9291edde18c12ccb745fa0',
 str(OLD/'freeze.json'):'470da01685d57be6330fba066acbad2455d871ab96fd34e416f946b43dfe4540',
 str(C/'persistent-string-promotion-boundary-builder-source-candidate-v3.json'):'34a94305c3121e42b845a81b886d588a51ed55bc276a097b7623d06bda52d92d',
 str(C/'persistent-string-promotion-boundary-builder-independent-source-review-v3.json'):'8fd0a104543bf8322bec03c09238204aa90d8b06f1aadc2e8daf2e3a3a562728',
 str(E/'launch-persistent-string-promotion-actual-v6.py'):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 str(E/'launch-persistent-string-promotion-actual-v8.py'):'8618c9df51015b1215d8d374a443c88be3937d981ea8123d6562c7b98ecffcc1',
 str(E/'launch-persistent-string-promotion-actual-v9.py'):'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f',
 str(E/'run-persistent-string-promotion-guard-v9.py'):'bd1b969ba85194df0a5438fa0d7ac7d62ada4ec83686f38e2dbb946b3b13823e',
 str(C/'persistent-string-promotion-launcher-candidate-v9.json'):'831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a',
 str(E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py'):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
 str(E/'persistent-string-promotion-recovery-gate-source-v9/observed_input_closure.py'):'912b12de6cd7595fb7b3c96dadee84cb2991206c6abceb1e3b986e59732ae9d9',
 str(C/'persistent-string-promotion-recovery-root-source-review-v9.json'):conservation['source_root_sha256'],
 str(C/'persistent-string-promotion-recovery-independent-source-review-v9.json'):conservation['source_peer_sha256'],
}
for p,h in controls.items():checked(p,h)
for name,h in [('boundary-bindings.inert.json','63c72b82811b6ffaedbba9698281c6a633b9a2af713bc26a825cac2989d00a82'),('root-issuance.inert.json','3baff4321ddc336c42ab586cfb541419873d0906825977fe3f4f52c7b155f6a0')]:
 b=checked(OLD/name,h)
 with (P/name).open('xb') as f:f.write(b)
 controls[str(OLD/name)]=h
predecessor={'schema':'persistent_string_promotion_boundary_builder_v4_predecessor_v1',
 'source':ref(OLD/'materialize_boundary.py'),'manifest':ref(OLD/'manifest.json'),'freeze':ref(OLD/'freeze.json'),
 'historical_independent_source_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v3.json'),
 'external_V8_root_dispatch_rejection':{'path':str(C/'persistent-string-promotion-recovery-root-dispatch-source-rejection-v8.json'),'sha256':'8a135b1c108688b2c75806ee728f86b84c3c917cf5e4b8f6293345265e2bbc9e'},
 'external_rejection_or_actual_witness_payloads_opened':False,'source_counterexamples':ref(P/'observation-prototype-results.json'),
 'draft_interface_obligations':ref(P/'draft-interface-obligations.json'),'predecessor_files_modified':False,
 'historical_source_clearance_does_not_resolve_new_observation_closure_issue':True,'proof_acceptance':False,'full_port_complete':False}
save(P/'predecessor-source.json',predecessor)
prototype=json.loads(checked(P/'observation-prototype-results.json'));integration=json.loads(checked(P/'production-integration-results.json'))
assert prototype['total']==74 and prototype['counts']=={'positive':35,'refusal':39}
assert integration['source']['sha256']==conservation['successor']['sha256'] and integration['total']>=60
assert prototype['full_prepare_or_materialize_executed'] is integration['full_prepare_or_materialize_executed'] is False
collection=json.loads(checked(P/'source-tool-collection.json'));assert all(x['tool_result']['exit_code']==0 for x in collection['successful_calls'])
assert collection['unexpected_failed_calls']==[]
names=['materialize_boundary.py','retained-snapshot-v4.py.txt','prepared-snapshot-access.py.txt','ADAPTER_PLAN.md',
 'draft01/retained-snapshot-v4.py.txt','draft01/prepared-snapshot-access.py.txt','draft-interface-obligations.json',
 'test-observation-prototype.py','observation-prototype-results.json','prototype-tool-collection.json',
 'build-v4.py','conservation.json','materializer-v4-delta.diff','test-production-integration.py','production-integration-results.json',
 'source-tool-collection.json','BOUNDARY_DESIGN.md','boundary-bindings.inert.json','root-issuance.inert.json','predecessor-source.json','freeze-source.py']
pins=dict(controls)
for name in names:
 b=checked(P/name);pins[str(P/name)]=sha(b)
 if name.endswith('.py'):compile(ast.parse(b),str(P/name),'exec')
manifest={'schema':'persistent_string_promotion_boundary_builder_source_manifest_v4','source':ref(P/'materialize_boundary.py'),
 'checked_files':pins,'checked_file_count':len(pins),'explicit_source_and_source_control_files_only':True,
 'metadata_reference_maps_dereferenced_during_freeze':False,'changed_definitions':conservation['changed_definitions'],
 'added_definitions':conservation['added_definitions'],'unchanged_definitions':conservation['unchanged_definitions'],
 'canonical_domain_and_protocol_schemas_preserved':True,'output_generation':'persistent-string-promotion-boundary-bindings-v9',
 'prototype_case_count':74,'production_integration_case_count':integration['total'],'unexpected_failed_source_attempts':0,
 'actual_boundary_validated':False,'actual_binary_or_alias_opened':False,'actual_prepare_or_gate_executed':False,
 'physical_identity_or_current_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_boundary_builder_source_freeze_v4','source':ref(P/'materialize_boundary.py'),
 'manifest':ref(P/'manifest.json'),'source_test_cases':74+integration['total'],'actual_templates_inert':True,
 'actual_boundary_validated':False,'actual_prepare_or_gate_executed':False,'physical_alias_observed':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(P/'freeze.json',freeze)
candidate={'schema':'persistent_string_promotion_boundary_builder_source_candidate_v4','source':ref(P/'materialize_boundary.py'),
 'contract':ref(P/'BOUNDARY_DESIGN.md'),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),
 'boundary_bindings':ref(P/'boundary-bindings.inert.json'),'root_issuance':ref(P/'root-issuance.inert.json'),
 'predecessor_source':predecessor['source'],'source_test_cases':74+integration['total'],
 'independent_source_review':None,'root_source_review':None,'actual_boundary_bindings':None,'actual_gate':None,
 'actual_guard_result':None,'actual_dispatch':None,'physical_alias_observation':None,
 'ready':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
target=C/'persistent-string-promotion-boundary-builder-source-candidate-v4.json';save(target,candidate)
for p,h in pins.items():checked(p,h)
print(json.dumps({'candidate':ref(target),'source':ref(P/'materialize_boundary.py'),'manifest':ref(P/'manifest.json'),'freeze':ref(P/'freeze.json'),
 'checked_file_count':len(pins),'source_test_cases':74+integration['total'],'actual_prepare_or_gate_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
