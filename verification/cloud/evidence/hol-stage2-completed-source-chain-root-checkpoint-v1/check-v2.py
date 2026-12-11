"""Root source/metadata checkpoint; no native input or operational entry is read/run."""
import ast
import datetime
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = Path(__file__).parent
F = E / 'hol-stage2-completed-source-chain-freeze-v1'
checked = {}

def read(path, expected=None):
    path = Path(path)
    assert path.is_relative_to(C) and path.resolve(strict=True) == path
    assert path.stat().st_size <= 4 * 2**20
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    assert expected is None or digest == expected, str(path)
    checked[str(path)] = {'sha256': digest, 'bytes': len(raw)}
    return raw

inventory = json.loads(read(F / 'inventory-v1.json', '8c529f25c0616f8c40286be43c4e184ee39d3455d46159d87770ec0cf7d1ac7f'))
allowlist = read(F / 'commit-allowlist.txt', '66b4dab80ddb85cbc53f043eaf4cd2071ad624d26d8fa0a1b9b2dbf05835c177').decode().splitlines()
assert len(allowlist) == len(set(allowlist)) == 109
assert len(inventory['packet_files']) == inventory['packet_file_count'] == 106
assert len(inventory['external_existing_dependencies']) == 13
for group, total in [('packet_files', 'packet_bytes'), ('external_existing_dependencies', 'external_dependency_bytes')]:
    assert sum(row['bytes'] for row in inventory[group].values()) == inventory[total]
    for relative, row in inventory[group].items():
        assert type(relative) is str and not relative.startswith('/') and '..' not in Path(relative).parts
        raw = read(R / relative, row['sha256'])
        assert len(raw) == row['bytes']
for relative in allowlist:
    assert relative in inventory['packet_files'] or relative.startswith(str(F.relative_to(R)) + '/')
    read(R / relative)
assert set(inventory['packet_files']).issubset(allowlist)

# Failed historical harnesses are evidence, not current executable candidates.
for relative in (
    'hol-stage2-metadata-reader-source-v2/metadata_reader_v2.py',
    'hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_binding_v3.py',
    'hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_receipt_v3.py',
    'hol-stage2-generation-clock-source-v3/generation_clock_v3.py',
):
    ast.parse(read(E / relative), filename=relative)

peer_paths = [
    'hol-stage2-metadata-reader-source-v2/independent-review-v1/review-v1.json',
    'hol-stage2-metadata-context-binding-source-v3/independent-review-v1/review-v1.json',
    'hol-stage2-metadata-context-binding-source-v3/independent-review-v1/clock-pin-review-v1.json',
]
peers = []
for relative in peer_paths:
    path = E / relative
    peer = json.loads(read(path))
    assert peer['source_review_passed'] is True
    assert all(peer[k] is False for k in ('execution_authorized', 'activation_authorized', 'proof_acceptance', 'full_port_complete'))
    peers.append({'path': str(path), 'sha256': checked[str(path)]['sha256']})

old_clock = read(E / 'hol-stage2-generation-clock-source-v2/generation_clock_v2.py').decode()
new_clock = read(E / 'hol-stage2-generation-clock-source-v3/generation_clock_v3.py').decode()
old_binder = '7fbbfd129e9414807b43505273c55d300b681a18599e5bab7497244046020eb3'
new_binder = '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2'
assert old_clock.count(old_binder) == 1 and new_clock == old_clock.replace(old_binder, new_binder)
reader = E / 'hol-stage2-metadata-reader-source-v2'
for name in ('metadata_reader_v2.py', 'ocaml_cmi_decoder_v2.ml'):
    assert read(reader / name) == read(reader / 'review-snapshot-v2' / name)
read(Path(__file__))
result = {
    'schema': 'hol_stage2_completed_source_chain_root_checkpoint_v1',
    'issuer': 'root',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Frozen source and retained peer metadata inventory; no operational source clearance or native execution acceptance.',
    'source_metadata_inventory_verified': True,
    'checked_files': checked,
    'packet_files': 106,
    'packet_bytes': inventory['packet_bytes'],
    'existing_dependencies': 13,
    'independent_source_reviews': peers,
    'clock_v3_only_changes_binder_pin': True,
    'canonical_reader_and_helper_equal_reviewed_snapshot': True,
    'remaining': [
        'instantiate exact initial context, artifact/native origins, source clearances and externally pinned clock plan',
        'run and independently admit all39 actual jobs and complete observer closure',
        'complete runtime capture, definition correspondences and final recursive audits',
    ],
    'native_payloads_read': False,
    'actual_jobs_run': False,
    'execution_authorization': False,
    'runtime_acceptance': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
output = C / 'hol-stage2-completed-source-chain-root-checkpoint-v1.json'
raw = (json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
with output.open('xb') as stream:
    stream.write(raw)
print(json.dumps({'output': str(output), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_files': len(checked), 'packet_files': 106, 'packet_bytes': inventory['packet_bytes'], 'actual_jobs_run': False, 'full_port_complete': False}, sort_keys=True))
