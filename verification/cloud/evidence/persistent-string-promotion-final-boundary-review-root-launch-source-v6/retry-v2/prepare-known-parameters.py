"""Record exact supplied metadata descriptors without reading capture payloads."""
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2'
pending = (H / 'PARAMETERS.pending.json').read_bytes()
assert hashlib.sha256(pending).hexdigest() == 'd4c0c77b4fd3a4c7a48d9dfb2b3feb0a4ee3844bca8b27657779abe205cb7e96'
parameters = json.loads(pending)
known = {
    'binding': '901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac',
    'preparation_result': '2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d',
    'capture_actual_acceptance': 'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',
    'capture_source_root_review': '491593abd5fd53c7ac7ef9af634e86a679de2d11883a7059304e22a513c29c83',
    'absence_source_root_review': 'f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206',
    'writer_source_root_review': '8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',
    'capsule_template': 'd66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073',
    'command_template': '3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589',
    'terminal_contract': '89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c',
}
for key, value in known.items():
    assert parameters['descriptors'][key]['sha256'] is None
    parameters['descriptors'][key]['sha256'] = value
unresolved = [key for key, value in parameters['descriptors'].items() if value['sha256'] is None]
assert sorted(unresolved) == ['absence_actual_acceptance', 'boundary_source_root_review']
acceptance_ref = parameters['descriptors']['capture_actual_acceptance']
raw = Path(acceptance_ref['path']).read_bytes()
assert hashlib.sha256(raw).hexdigest() == acceptance_ref['sha256']
acceptance = json.loads(raw)
assert acceptance['actual_full_preparation_accepted'] is True
assert acceptance['preparation_result'] == parameters['descriptors']['preparation_result']
assert acceptance['history'] == {'path': str(E / 'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'),
                                 'sha256': 'f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f'}
assert acceptance['input_count'] == 7719 and acceptance['input_bytes_per_pass'] == 1666193488
assert acceptance['proof_acceptance'] is False and acceptance['full_port_complete'] is False
def save(name, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(data)
    return {'path': str(H / name), 'sha256': hashlib.sha256(data).hexdigest()}
parameter_ref = save('PARAMETERS.capture-accepted.json', parameters)
support = save('known-parameter-support.json', {
    'schema': 'persistent_string_promotion_boundary_launch_v6_known_parameters_v1',
    'parameters': parameter_ref, 'unresolved_descriptors': sorted(unresolved),
    'selection_root_review': {'path': str(C / 'persistent-string-promotion-boundary-selection-root-draft-review-v7.json'),
                              'sha256': 'b31cac446275bff2cf181488f77d4497ad10b1cf7068f76c15f632ac6d0b91de'},
    'history': acceptance['history'], 'capture_acceptance_metadata_read': acceptance_ref,
    'capture_source_applicability_root_review': {'path': str(C / 'persistent-string-promotion-capture-v8-source-applicability-root-review-v1.json'),
                                                'sha256': 'c8df6b0312d81da02faaf77c90e1af7862b831f35333b3f6f7335271cc92b7cf'},
    'binding_prepared_result_history_or_runtime_payloads_read': False,
    'capsule_issued': False, 'boundary_confirmation_executed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'parameters': parameter_ref, 'support': support, 'unresolved': sorted(unresolved)}, sort_keys=True))
