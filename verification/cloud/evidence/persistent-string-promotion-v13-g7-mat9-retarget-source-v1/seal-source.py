"""Finite staged source-only seal; no actual root/peer/MAT9 resolution."""
import hashlib
import json
from pathlib import Path

O = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-retarget-source-v1')
OWN = ('build.draft01.py', 'build.draft02.py', 'build.draft03.py', 'test-source.py',
       'regression.json', 'parameters.pending.json', 'api-contract.json', 'author-tool-return.json', 'README.md', 'seal-source.py')
PEER = {
    'review.json': '80fbf9fbc4cd1d35f870b74df602f6b7e6d08bfae23fd2fc5c4065cb2799aae7',
    'source-manifest.json': 'ea5d21db4e0cfd2682b92a83b4504dfbff01542d18bd2b269335df790455904f',
    'freeze.json': '0702988ab62ac0b8a99cf2444b600a43100788cd72ddbbcb0146b1697f9a7089',
}

def sha(raw): return hashlib.sha256(raw).hexdigest()
def read(path, expected=None):
    with path.open('rb') as stream: raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20 and (expected is None or sha(raw) == expected)
    return raw
def enc(value): return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
def write(name, raw):
    with (O / name).open('xb') as stream: stream.write(raw)

regression_raw = read(O / 'regression.json', '33215f8829a52a9f827c8f80446f4e47109e06eb5f1636b56e486dab65c4729c')
regression = json.loads(regression_raw)
builder = regression['selected_builder']
assert builder['sha256'] == 'd8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585'
api_raw = read(O / 'api-contract.json', 'bd15b830be8249a5d4d427d4a51eaa8380bb325b0ecb474feb1df60a078da495')
api = json.loads(api_raw)
assert api['pending_parameters']['source_root'] is None and api['pending_parameters']['source_peer'] is None
assert api['actual_output_descriptor'] is None and regression['fixture_output_source_written'] is False
offline = {}
for path, value in regression['checked_source_and_metadata'].items(): offline[path] = sha(read(Path(path), value['sha256']))
for name in OWN: offline[str(O / name)] = sha(read(O / name))
for name, expected in PEER.items(): offline[str(O / 'independent-v1' / name)] = sha(read(O / 'independent-v1' / name, expected))
offline.pop(builder['path'])
actual = json.loads(read(O / 'author-tool-return.json'))
assert actual['exit_code'] == 0 and actual['chunk_id'] == 'e45596'
assert json.loads(actual['output'])['regression_sha256'] == sha(regression_raw)
peer = json.loads(read(O / 'independent-v1/review.json'))
assert peer['full_port_complete'] is False and peer['proof_acceptance'] is False
assert builder['sha256'] in json.dumps(peer, sort_keys=True)
manifest = {
    'schema': 'promotion_v13_g7_mat9_staged_source_manifest_v1',
    'selected_builder': builder,
    'checked_files': {builder['path']: builder['sha256']},
    'offline_audit_checked_files': offline,
    'api_contract': {'path': str(O / 'api-contract.json'), 'sha256': sha(api_raw)},
    'independent_source_review': {'path': str(O / 'independent-v1/review.json'), 'sha256': PEER['review.json']},
    'author_regression': {'path': str(O / 'regression.json'), 'sha256': sha(regression_raw)},
    'own_packet_allowlist': [str(O / name) for name in OWN],
    'actual_combined_root_descriptor': None, 'actual_combined_peer_descriptor': None,
    'actual_MAT9_output_descriptor': None,
    'fictional_positive_fixture_authority_or_output_written': False,
    'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
manifest_raw = enc(manifest)
write('source-manifest.json', manifest_raw)
freeze = {
    'schema': 'promotion_v13_g7_mat9_staged_source_freeze_v1',
    'source_manifest': {'path': str(O / 'source-manifest.json'), 'sha256': sha(manifest_raw)},
    'selected_builder': builder, 'selected_source_pin_count': 1, 'offline_pin_count': len(offline),
    'own_packet_allowlist': manifest['own_packet_allowlist'] + [str(O / name) for name in ('source-manifest.json', 'freeze.json', 'seal-tool-return.json')],
    'actual_combined_reviews_resolved': False, 'actual_MAT9_source_generated': False,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
frozen = enc(freeze)
write('freeze.json', frozen)
print(json.dumps({'source_manifest_sha256': sha(manifest_raw), 'freeze_sha256': sha(frozen), 'selected_builder_sha256': builder['sha256'], 'selected_source_pin_count': 1, 'offline_pin_count': len(offline), 'actual_reviews_and_MAT9_remain_null': True, 'full_port_complete': False}, sort_keys=True))
