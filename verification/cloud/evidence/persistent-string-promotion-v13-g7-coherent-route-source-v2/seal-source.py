"""Finite offline seal; requires already-observed independent source pins."""
import hashlib
import json
import re
from pathlib import Path

O = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-source-v2')
OWN = ('build.draft01.py', 'test-and-hold.py', 'regression.json', 'author-tool-return.json',
       'placement-inputs.json', 'README.md', 'source-peer-pins.json', 'seal-source.py',
       'held/recovery_operational_v14.py', 'held/plan-v14.json', 'held/outer-v14.py', 'held/guard-v14.py')

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected=None):
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20 and (expected is None or sha(raw) == expected)
    return raw

def enc(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def write(name, raw):
    with (O / name).open('xb') as stream:
        stream.write(raw)

regression_raw = read(O / 'regression.json', '0159663538df097e8fec02bea4199053cb2fa0bcbd69447d19d70bb001a14456')
regression = json.loads(regression_raw)
assert regression['selected_builder']['sha256'] == '0a0a685ddc4fb03bfeb919e05afa5e5df6a548bbbe472aa969fc014527c8b372'
assert regression['derivation']['new_source_input_count'] == 893
checked = {}
for path, row in regression['checked_source_and_metadata'].items():
    checked[path] = sha(read(Path(path), row['sha256']))
api_raw = read(O / 'placement-inputs.json', 'c0932508e89326de7ad2c5c31dbeb53abb3e56a2142e30082de3f8b9580e6961')
api = json.loads(api_raw)
assert api['input_count'] == len(api['input_metadata']) == 9 and api['input_bytes'] == 991739
assert api['held_outputs'] == regression['held_outputs']
peer_pins = json.loads(read(O / 'source-peer-pins.json'))
assert set(peer_pins) == {'source_review', 'source_manifest', 'source_freeze'}
for value in peer_pins.values():
    assert type(value) is dict and set(value) == {'path', 'sha256'}
    path = Path(value['path'])
    assert str(path).startswith(str(O / 'independent-v1') + '/') and '..' not in path.parts
    assert re.fullmatch('[0-9a-f]{64}', value['sha256'])
    checked[str(path)] = sha(read(path, value['sha256']))
peer = json.loads(read(Path(peer_pins['source_review']['path'])))
assert peer['full_port_complete'] is False and peer['proof_acceptance'] is False
assert peer['source_review_passed'] is True and peer['source_API_review_passed'] is True
assert peer['combined_source_sufficiency_passed'] is False
assert regression['selected_builder']['sha256'] in json.dumps(peer, sort_keys=True)
for name in OWN:
    checked[str(O / name)] = sha(read(O / name))
actual = json.loads(read(O / 'author-tool-return.json'))
assert actual['chunk_id'] == '1f97a1' and actual['exit_code'] == 0
assert json.loads(actual['output'])['regression_sha256'] == sha(regression_raw)
manifest = {
    'schema': 'promotion_v13_g7_893_coherent_held_source_manifest_v1',
    'selected_builder': regression['selected_builder'],
    'held_outputs': regression['held_outputs'],
    'source_api_and_exact_metadata_inputs': {'path': str(O / 'placement-inputs.json'), 'sha256': sha(api_raw)},
    'independent_source_review': peer_pins['source_review'],
    'independent_source_manifest': peer_pins['source_manifest'],
    'independent_source_freeze': peer_pins['source_freeze'],
    'author_regression': {'path': str(O / 'regression.json'), 'sha256': sha(regression_raw)},
    'checked_files': checked,
    'own_packet_allowlist': [str(O / name) for name in OWN],
    'old_source_input_count': 892, 'held_plan_source_input_count': 893,
    'all_original892_source_inputs_retained': True,
    'five_new_repair_provenance_leaves_remain_offline': True,
    'future_combined_map_sufficiency_and_old_review_scope_audit_pending': True,
    'component901_minimum_is_not_complete_combined_authority_or_total_selection': True,
    'actual_target_placement_record': None, 'canonical_source_clearance': None,
    'combined_source_clearance': None,
    'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
manifest_raw = enc(manifest)
write('source-manifest.json', manifest_raw)
freeze = {
    'schema': 'promotion_v13_g7_893_coherent_held_source_freeze_v1',
    'source_manifest': {'path': str(O / 'source-manifest.json'), 'sha256': sha(manifest_raw)},
    'selected_builder': regression['selected_builder'], 'held_outputs': regression['held_outputs'],
    'checked_pin_count': len(checked),
    'own_packet_allowlist': manifest['own_packet_allowlist'] + [str(O / name) for name in ('source-manifest.json', 'freeze.json', 'seal-tool-return.json')],
    'source_only': True, 'combined_source_map_authority_complete': False,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
freeze_raw = enc(freeze)
write('freeze.json', freeze_raw)
print(json.dumps({'source_manifest_sha256': sha(manifest_raw), 'freeze_sha256': sha(freeze_raw), 'checked_pin_count': len(checked), 'selected_builder_sha256': regression['selected_builder']['sha256'], 'held_source_bytes': regression['held_source_bytes'], 'full_port_complete': False}, sort_keys=True))
