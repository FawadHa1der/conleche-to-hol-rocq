"""Finite metadata-only additive seal; no directory scan or operational calls."""
import hashlib
import json
from pathlib import Path

OUT = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-anchor-key-repair-source-v1')
OWN = ('build-and-check.py', 'build-and-check.failed01.py', 'author-first-tool-return.json',
       'author-tool-return.json', 'recovery_operational_v13.candidate.py', 'candidate.diff',
       'regression.json', 'README.md', 'seal-source.py')
PEER = {
    'review.json': '53830fe3c12d9dbe7dfa094a235b8be04d1ffc05e5c997c1eb820125a2de8ecb',
    'source-manifest.json': '4220995178d12a3b1201ebe2a0c969e5cabcc246f68bad4a3a41999ed1bd0e9d',
    'freeze.json': 'b1a40714477360f755303a1ed79c0b08626e57356a818448188d8c1466078c55',
}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def raw(path):
    with path.open('rb') as stream:
        value = stream.read(16 * 2**20 + 1)
    assert len(value) <= 16 * 2**20
    return value

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

def write(name, value):
    with (OUT / name).open('xb') as stream:
        stream.write(value)

report_raw = raw(OUT / 'regression.json')
assert sha(report_raw) == '077d4649b254086f427a62eada98a1a4bfd99daad3341a77acf83c257bc87360'
report = json.loads(report_raw)
checked = {path: row['sha256'] for path, row in report['bounded_authenticated_metadata'].items()}
for path, expected in checked.items():
    assert sha(raw(Path(path))) == expected
for name in OWN:
    checked[str(OUT / name)] = sha(raw(OUT / name))
for name, expected in PEER.items():
    path = OUT / 'independent-v1' / name
    assert sha(raw(path)) == expected
    checked[str(path)] = expected
actual = json.loads(raw(OUT / 'author-tool-return.json'))
assert actual['exit_code'] == 0 and actual['chunk_id'] == '16c12b'
assert json.loads(actual['output'])['candidate_sha256'] == report['candidate']['sha256']
manifest = {
    'schema': 'promotion_v13_g7_anchor_key_repair_source_manifest_v1',
    'candidate': report['candidate'], 'source': report['source'],
    'checked_files': checked, 'own_packet_allowlist': [str(OUT / name) for name in OWN],
    'author_regression': {'path': str(OUT / 'regression.json'), 'sha256': sha(report_raw)},
    'independent_source_review': {'path': str(OUT / 'independent-v1/review.json'), 'sha256': PEER['review.json']},
    'source_only': True, 'execution_authorization': False, 'proof_acceptance': False,
    'full_port_complete': False,
}
manifest_raw = encode(manifest)
write('source-manifest.json', manifest_raw)
freeze = {
    'schema': 'promotion_v13_g7_anchor_key_repair_source_freeze_v1',
    'source_manifest': {'path': str(OUT / 'source-manifest.json'), 'sha256': sha(manifest_raw)},
    'candidate': report['candidate'], 'checked_pin_count': len(checked),
    'own_packet_allowlist': manifest['own_packet_allowlist'] + [str(OUT / 'source-manifest.json'), str(OUT / 'freeze.json'), str(OUT / 'seal-tool-return.json')],
    'source_only': True, 'execution_authorization': False, 'proof_acceptance': False,
    'full_port_complete': False,
}
freeze_raw = encode(freeze)
write('freeze.json', freeze_raw)
print(json.dumps({'source_manifest_sha256': sha(manifest_raw), 'freeze_sha256': sha(freeze_raw), 'checked_pin_count': len(checked), 'candidate_sha256': report['candidate']['sha256'], 'full_port_complete': False}, sort_keys=True))
