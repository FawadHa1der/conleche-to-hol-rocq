"""Copy and seal literal-only capsule issuer source; never execute either helper."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2'
F = H / 'issuer-final-v1'
O = E / 'persistent-string-promotion-final-boundary-review-root-launch-v6'
ISSUER_SHA = '68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536'
CONFIRM_SHA = '190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7'
PARAMETER_SHA = '9be97759a1f74bb720b46348bfbd5e518bd9cedf129254c4a4f8b82648e049bc'
pins = {}
def read(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(C)
    raw = path.read_bytes()
    assert len(raw) <= 16 * 2**20
    digest = hashlib.sha256(raw).hexdigest()
    assert expected is None or digest == expected, str(path)
    assert str(path) not in pins or pins[str(path)] == digest
    pins[str(path)] = digest
    return raw
def doc(path, expected=None):
    return json.loads(read(path, expected))
def save(path, value):
    raw = value if type(value) is bytes else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(raw)
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}
parameters = doc(H / 'PARAMETERS.resolved.json', PARAMETER_SHA)
refs = parameters['descriptors']
assert all(type(value['sha256']) is str and len(value['sha256']) == 64 for value in refs.values())
assert refs['absence_actual_acceptance']['sha256'] == '69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5'
assert refs['boundary_source_root_review']['sha256'] == 'eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec'
metadata = {}
for key, value in refs.items():
    if key not in ('binding', 'preparation_result'):
        metadata[key] = doc(value['path'], value['sha256'])
assert metadata['absence_actual_acceptance']['full_actual_collection_verified'] is True
assert metadata['boundary_source_root_review']['source_review_passed'] is True
assert metadata['boundary_source_root_review']['blocking_findings'] == []
assert metadata['capture_actual_acceptance']['actual_full_preparation_accepted'] is True
assert metadata['capture_actual_acceptance']['preparation_result'] == refs['preparation_result']
applicability = {
    str(E / 'persistent-string-promotion-capture-v8-source-applicability-v1/source-applicability.json'): '923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07',
    str(C / 'persistent-string-promotion-capture-v8-source-applicability-independent-review-v1.json'): 'f7f148523b1995129d4c4bc0e2200a27667e3b63c48ef6fa17ede63b3c617f48',
    str(C / 'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json'): 'c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf',
}
assert all(metadata['boundary_source_root_review']['checked_files'].get(path) == digest for path, digest in applicability.items())
for path, digest in applicability.items():
    read(path, digest)
generation = doc(H / 'source-generation.json')
assert generation['parameters'] == {'path': str(H / 'PARAMETERS.resolved.json'), 'sha256': PARAMETER_SHA}
assert generation['external_control_descriptors_bound_without_dereferencing'] == refs
assert generation['root_issuance_or_confirmation_executed'] is False
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    assert parameters[key] is generation[key] is False
issuer_raw = read(H / 'issue-capsule.candidate.py', ISSUER_SHA)
confirm_raw = read(H / 'confirm-boundary.candidate.py', CONFIRM_SHA)
assert read(O / 'confirm-boundary.py', CONFIRM_SHA) == confirm_raw
for name, count, function_count in (('issue-capsule', 32, 6), ('confirm-boundary', 7, 5)):
    conservation = doc(H / (name + '.conservation.json'))
    assert conservation['literal_count'] == count and len(conservation['unchanged_functions']) == function_count
    assert conservation['all_function_bytes_and_AST_unchanged'] is True and conservation['all_other_AST_unchanged'] is True
    baseline = conservation['baseline']
    old = read(baseline['path'], baseline['sha256']).decode()
    new = issuer_raw.decode() if name == 'issue-capsule' else confirm_raw.decode()
    def definitions(text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)}
    assert definitions(old) == definitions(new)
issuer = save(O / 'issue-capsule.py', issuer_raw)
read(issuer['path'], issuer['sha256'])
context = save(F / 'source-context.json', {
    'schema': 'persistent_string_promotion_boundary_capsule_issuer_source_context_v6',
    'source': issuer, 'confirmed_existing_confirmer': {'path': str(O / 'confirm-boundary.py'), 'sha256': CONFIRM_SHA},
    'resolved_parameters': {'path': str(H / 'PARAMETERS.resolved.json'), 'sha256': PARAMETER_SHA},
    'bound_descriptor_map': refs, 'selected_capture_v8_applicability_closure': applicability,
    'driver_root_review_binds_full_applicability_closure': True,
    'inert_capsule_template_null_actual_hashes_resolved_only_by_unchanged_runtime_fixed_path_reads': True,
    'binding_and_preparation_result_payloads_not_dereferenced': True, 'nested_checked_maps_not_followed': True,
    'only_source_copied': True, 'capsule_issued': False, 'confirmation_executed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
read(context['path'], context['sha256'])
for name in ('build-companions.py', 'adapt.py', 'derivation.json', 'test-companions.py',
             'fictional-results.json', 'adaptation-dispatch.json', 'fictional-dispatch.json',
             'generation-dispatch.json', 'CONTRACT.md'):
    read(H / name)
tests = doc(H / 'fictional-results.json')
assert tests['total'] == 43 and tests['positive'] == 9 and tests['refusal'] == 34
dispatch = doc(H / 'generation-dispatch.json')
assert dispatch['tool'] == 'exec_command' and dispatch['tool_result']['chunk_id'] == '15c58c' and dispatch['tool_result']['exit_code'] == 0
assert json.loads(dispatch['tool_result']['output']) == generation
read(F / 'finalize-source.py')
manifest = save(F / 'manifest.json', {
    'schema': 'persistent_string_promotion_boundary_capsule_issuer_source_manifest_v6',
    'checked_files': dict(sorted(pins.items())), 'source': issuer,
    'confirmed_existing_confirmer': {'path': str(O / 'confirm-boundary.py'), 'sha256': CONFIRM_SHA},
    'declared_unopened_binding': refs['binding'], 'declared_unopened_preparation': refs['preparation_result'],
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
freeze = save(F / 'freeze.json', {
    'schema': 'persistent_string_promotion_boundary_capsule_issuer_source_freeze_v6',
    'manifest': manifest, 'source': issuer, 'source_context': context,
    'issuer_six_functions_and_remaining_AST_unchanged': True, 'issuer_literal_changes': 32,
    'existing_confirm_source_preserved': True, 'confirmer_five_functions_and_remaining_AST_unchanged': True,
    'author_fictional_source_checks': 43, 'capsule_issued': False, 'confirmation_executed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'source': issuer, 'manifest': manifest, 'freeze': freeze, 'source_context': context, 'finite_control_count': len(pins)}, sort_keys=True))
