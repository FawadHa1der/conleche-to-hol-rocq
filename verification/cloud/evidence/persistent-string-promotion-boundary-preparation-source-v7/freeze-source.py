"""Seal only complete capture/acceptance source controls; never run a helper."""
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-boundary-preparation-source-v7'
OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6'


def need(value, message):
    if not value:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def put(path, value):
    raw = encode(value)
    with path.open('xb') as stream:
        stream.write(raw)
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest()}


def main():
    pins = {}
    def read(path, expected=None):
        path = Path(path)
        raw = path.read_bytes()
        need(len(raw) <= 16 * 2**20, 'finite source/control metadata only')
        digest = hashlib.sha256(raw).hexdigest()
        need(expected is None or digest == expected, 'exact source/control hash')
        need(str(path) not in pins or pins[str(path)] == digest, 'consistent source/control pin')
        pins[str(path)] = digest
        return raw
    def doc(path, expected=None):
        return json.loads(read(path, expected))
    def byref(value):
        need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact generated reference')
        return doc(value['path'], value['sha256'])
    generation = doc(H / 'source-generation.json')
    acceptance = doc(H / 'acceptance/source-generation.json')
    issuer = doc(H / 'issuer-generation.json')
    for record in (generation, acceptance, issuer):
        for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
            need(record[key] is False, 'inert source scope')
    issuer_conservation = byref(issuer['conservation'])
    need(issuer_conservation['literal_count'] == 5 and len(issuer_conservation['unchanged_functions']) == 2
         and issuer_conservation['all_function_bytes_and_AST_unchanged'] is True
         and issuer_conservation['all_other_AST_unchanged'] is True
         and issuer_conservation['resource_and_dispatch_logic_unchanged'] is True, 'issuer conservation')
    need(issuer['request_issued'] is False, 'issuer source is inert')
    for value in (issuer['source'], issuer['baseline']):
        read(value['path'], value['sha256'])
    params = byref(generation['parameters'])
    need(params['selection_root_review']['sha256'] is not None, 'final root selection clearance required')
    need(generation['binding'] == params['binding'] and generation['selection_root_review'] == params['selection_root_review'],
         'concrete reviewed selection anchors')
    conservation = byref(generation['conservation'])
    need(len(conservation['changed_assignments']) == 8 and len(conservation['unchanged_functions_and_class']) == 25
         and conservation['all_function_and_class_bytes_unchanged'] is True
         and conservation['all_other_module_AST_unchanged'] is True, 'capture conservation')
    acceptance_conservation = byref(acceptance['conservation'])
    need(acceptance_conservation['literal_replacement_count'] == 21
         and len(acceptance_conservation['unchanged_functions']) == 4
         and acceptance_conservation['function_bytes_and_AST_unchanged'] is True
         and acceptance_conservation['all_other_AST_unchanged'] is True, 'acceptance conservation')
    for name in ('source', 'command_template', 'terminal_contract', 'root_request_template'):
        value = generation[name]
        read(value['path'], value['sha256'])
    read(acceptance['candidate']['path'], acceptance['candidate']['sha256'])
    byref(acceptance['contract'])
    byref(acceptance['parameters'])
    for metadata_ref in (generation['metadata_reads'], acceptance['source_metadata_reads']):
        for value in byref(metadata_ref):
            read(value['path'], value['sha256'])
    names = ('CONTRACT.md', 'build-v7.py', 'test-generator.py', 'freeze-source.py', 'adapt-generator.py', 'generator-derivation.json', 'generator-adaptation-dispatch.json', 'adapt-freezer.py', 'freezer-derivation.json', 'freezer-adaptation-dispatch.json', 'PARAMETERS.pending.json', 'generator-fictional-results.json', 'generator-fictional-dispatch.json', 'generation-dispatch.json', 'acceptance/CONTRACT.md', 'acceptance/build-acceptance.py', 'acceptance/test-source.py', 'acceptance/PARAMETERS.pending.json', 'acceptance/contract-derivation.json', 'acceptance/contract-tool-return.json', 'acceptance/derive-scaffold.py', 'acceptance/scaffold-derivation.json', 'acceptance/scaffold-tool-return.json', 'acceptance/source-test-results.json', 'acceptance/source-tests-tool-return.json', 'acceptance/generation-dispatch.json')
    names += ('derive-issuer.py', 'issuer-generation-dispatch.json', 'bind-issuer-to-freezer.py',
              'freezer-issuer-binding.json', 'freezer-issuer-binding-dispatch.json', 'freeze-source.before-issuer.py')
    for name in names:
        read(H / name)
    capture_tests = doc(H / 'generator-fictional-results.json')
    acceptance_tests = doc(H / 'acceptance/source-test-results.json')
    need(capture_tests['total'] == 52 and capture_tests['positive'] == 10 and capture_tests['refusal'] == 42,
         'complete capture source test receipt')
    need(acceptance_tests['count'] == 50 and acceptance_tests['positive'] == 5 and acceptance_tests['refusals'] == 45,
         'complete acceptance source test receipt')
    for value in (generation['source'], acceptance['candidate']):
        need(pins[value['path']] == value['sha256'], 'exact sealed source')
    manifest = put(H / 'manifest.json', {
        'schema': 'persistent_string_promotion_boundary_preparation_source_manifest_v7',
        'checked_files': dict(sorted(pins.items())), 'externally_declared_binding': generation['binding'],
        'declared_input_count': generation['expected_input_count'], 'declared_input_bytes': generation['expected_input_bytes'],
        'selection_root_review': generation['selection_root_review'], 'binding_metadata_read': True,
        'binding_input_payloads_read_or_statted': False, 'actual_prepare_or_acceptance_executed': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
    })
    freeze = put(H / 'freeze.json', {
        'schema': 'persistent_string_promotion_boundary_preparation_source_freeze_v7',
        'manifest': manifest, 'source': generation['source'], 'acceptance_helper': acceptance['candidate'], 'request_issuer': issuer['source'],
        'eight_assignments_changed': True, 'all_twenty_five_capture_definitions_and_other_AST_unchanged': True,
        'acceptance_twenty_one_literal_changes_only': True, 'acceptance_all_four_functions_unchanged': True,
        'capture_source_fictional_checks': 52, 'acceptance_source_fictional_checks': 50,
        'actual_prepare_or_capture_or_acceptance_executed': False, 'execution_authorization': False,
        'proof_acceptance': False, 'full_port_complete': False,
    })
    candidate = put(C / 'persistent-string-promotion-boundary-preparation-source-candidate-v7.json', {
        'schema': 'persistent_string_promotion_boundary_preparation_source_candidate_v7',
        'status': 'source_frozen_pending_independent_and_root_clearance', 'source': generation['source'],
        'manifest': manifest, 'freeze': freeze, 'command_template': generation['command_template'],
        'terminal_contract': generation['terminal_contract'], 'root_request_template': generation['root_request_template'],
        'binding': generation['binding'], 'selection_root_review': generation['selection_root_review'],
        'expected_input_count': generation['expected_input_count'], 'expected_input_bytes': generation['expected_input_bytes'],
        'acceptance_helper': acceptance['candidate'], 'acceptance_contract': acceptance['contract'], 'request_issuer': issuer['source'],
        'ready': False, 'execution_authorization': False, 'compiler_launch_authorized': False,
        'proof_acceptance': False, 'full_port_complete': False,
    })
    print(json.dumps({'candidate': candidate, 'manifest': manifest, 'freeze': freeze,
                      'source': generation['source'], 'acceptance_helper': acceptance['candidate'],
                      'source_control_files': len(pins), 'request_issuer': issuer['source']}, sort_keys=True))


if __name__ == '__main__':
    main()
