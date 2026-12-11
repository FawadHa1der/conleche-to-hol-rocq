"""Freeze the complete static confirmation source packet, never its runtime."""
import hashlib
import json
from pathlib import Path

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2/confirm-static-v1')
pins = {}
def read(path, expected=None):
    data = Path(path).read_bytes()
    assert len(data) <= 16 * 2**20
    digest = hashlib.sha256(data).hexdigest()
    assert expected is None or digest == expected
    pins[str(path)] = digest
    return data
def doc(path):
    return json.loads(read(path))
def save(path, value):
    data = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as stream:
        stream.write(data)
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}
generation = doc(H / 'source-generation.json')
conservation = doc(H / 'conservation.json')
tests = doc(H / 'test-results.json')
assert tests['total'] == 23 and tests['positive'] == 5 and tests['refusal'] == 18
assert conservation['literal_count'] == 7 and len(conservation['unchanged_functions']) == 5
assert conservation['all_function_bytes_and_AST_unchanged'] and conservation['all_other_AST_unchanged']
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    assert generation[key] is False
assert generation['confirmation_executed'] is False and generation['capsule_issued'] is False
for path, digest in generation['checked_source_and_static_metadata'].items():
    read(path, digest)
read(generation['source']['path'], generation['source']['sha256'])
for name in ('CONTRACT.md', 'derive-confirm.py', 'test-static.py', 'test-dispatch.json', 'generation-dispatch.json', 'freeze-source.py'):
    read(H / name)
manifest = save(H / 'manifest.json', {
    'schema': 'persistent_string_promotion_boundary_confirm_v6_static_source_manifest_v1',
    'checked_files': dict(sorted(pins.items())), 'source': generation['source'],
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
freeze = save(H / 'freeze.json', {
    'schema': 'persistent_string_promotion_boundary_confirm_v6_static_source_freeze_v1',
    'manifest': manifest, 'source': generation['source'], 'static_source_checks': 23,
    'seven_literal_changes_only': True, 'all_five_functions_unchanged': True,
    'independent_source_review_pending': True, 'confirmation_executed': False,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'source': generation['source'], 'manifest': manifest, 'freeze': freeze, 'finite_control_count': len(pins)}, sort_keys=True))
