"""Finite additive seal of the reviewed 898-input held route design."""
import hashlib
import json
from pathlib import Path

O = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-source-v1')
OWN = ('build.draft01.py', 'build.draft02.py', 'test-and-hold.py', 'test-isolation-v2.py',
       'regression.json', 'regression-v2.json', 'author-tool-return.json', 'author-v2-tool-return.json',
       'held/recovery_operational_v14.py', 'held/plan-v14.json', 'held/outer-v14.py', 'held/guard-v14.py',
       'README.md', 'seal-source.py')
PEER = {
    'review.json': 'c7b8a8bb4a079c954de1f834d65c6335b62c8b63205b4bc084e4e3802c1459f8',
    'source-manifest.json': '0e9f414fb65acbf49a647d98c258ed642793ec44edd23bcbab177e41bc18082c',
    'freeze.json': 'ed23dd4c72d72520e282654e3af2920a8dda7320aa4b976ca388525eddd849e1',
    'context-requirements.json': 'e6348d61901da19d7e0717fea18faf539da2adba6fee50fa5eeb73d5bdf94d37',
}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected=None):
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20 and (expected is None or sha(raw) == expected)
    return raw

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def write(name, raw):
    with (O / name).open('xb') as stream:
        stream.write(raw)

first_raw = read(O / 'regression.json', '83c917b512d48f1da29cc6faefb9d8430c036077a617b03b95668b7e78739fa5')
second_raw = read(O / 'regression-v2.json', '472e702728a5c5eb2bb59ca17b88b54326b8e3bf4baf4f041d7201fd6798cbd9')
first, second = json.loads(first_raw), json.loads(second_raw)
assert second['selected_builder']['sha256'] == '2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397'
assert second['all_four_held_outputs_and_derivation_unchanged'] is True
checked = {}
for path, row in first['checked_source_and_metadata'].items():
    checked[path] = sha(read(Path(path), row['sha256']))
for path, expected in second['checked_files'].items():
    digest = sha(read(Path(path), expected))
    assert path not in checked or checked[path] == digest
    checked[path] = digest
for name in OWN:
    checked[str(O / name)] = sha(read(O / name))
for name, expected in PEER.items():
    checked[str(O / 'independent-v1' / name)] = sha(read(O / 'independent-v1' / name, expected))
for filename, chunk in (('author-tool-return.json', '545497'), ('author-v2-tool-return.json', '223fbb')):
    actual = json.loads(read(O / filename))
    assert actual['exit_code'] == 0 and actual['chunk_id'] == chunk
peer = json.loads(read(O / 'independent-v1/review.json'))
assert peer.get('full_port_complete') is False and peer.get('proof_acceptance') is False
manifest = {
    'schema': 'promotion_v13_g7_coherent_held_route_source_manifest_v1',
    'selected_builder': second['selected_builder'],
    'held_outputs': first['held_outputs'],
    'author_regression': {'path': str(O / 'regression.json'), 'sha256': sha(first_raw)},
    'author_returned_metadata_isolation_regression': {'path': str(O / 'regression-v2.json'), 'sha256': sha(second_raw)},
    'independent_source_review': {'path': str(O / 'independent-v1/review.json'), 'sha256': PEER['review.json']},
    'checked_files': checked,
    'own_packet_allowlist': [str(O / name) for name in OWN],
    'plan_explicit_source_input_count': 898,
    'all_original892_source_inputs_retained': True,
    'new_explicit_input_count': 6,
    'selection_scope': 'Current reviewed design explicitly selects five repair-provenance leaves and one operational helper. Context descriptors alone do not require the five leaves. A narrower design would require new held source bytes and review; this frozen design is unchanged.',
    'actual_target_placement_record': None, 'canonical_helper_source_clearance': None,
    'combined_root_source_clearance': None, 'combined_peer_source_clearance': None,
    'metadata_only_source_review': True, 'execution_authorization': False,
    'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
}
raw = encode(manifest)
write('source-manifest.json', raw)
freeze = {
    'schema': 'promotion_v13_g7_coherent_held_route_source_freeze_v1',
    'source_manifest': {'path': str(O / 'source-manifest.json'), 'sha256': sha(raw)},
    'selected_builder': second['selected_builder'], 'held_outputs': first['held_outputs'],
    'checked_pin_count': len(checked),
    'own_packet_allowlist': manifest['own_packet_allowlist'] + [str(O / name) for name in ('source-manifest.json', 'freeze.json', 'seal-tool-return.json')],
    'source_only': True, 'actual_target_placement_record': None,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
frozen = encode(freeze)
write('freeze.json', frozen)
print(json.dumps({'source_manifest_sha256': sha(raw), 'freeze_sha256': sha(frozen), 'checked_pin_count': len(checked), 'selected_builder_sha256': second['selected_builder']['sha256'], 'held_source_bytes': sum(row['bytes'] for row in first['held_outputs'].values()), 'full_port_complete': False}, sort_keys=True))
