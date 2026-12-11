"""Root inventory/conservation checkpoint; no operational entry or native read."""
import ast
import datetime
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
F = E / 'hol-stage2-full39-source-chain-freeze-v2'
checked = {}
allowed_external_sources = set()
def read(path, expected=None):
    path = Path(path)
    assert (path.is_relative_to(C) or path in allowed_external_sources) and path.resolve(strict=True) == path and path.stat().st_size <= 4*2**20
    raw = path.read_bytes(); sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, str(path)
    checked[str(path)] = {'sha256': sha, 'bytes': len(raw)}
    return raw
def defs(source):
    return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

inventory = json.loads(read(F/'inventory-v2.json', '5e949b62d41a1a624efb8972a2317740482c4cdd436184125d16d3e246301b1c'))
allowed_external_sources = {R/p for p in inventory['external_existing_dependencies'] if not (R/p).is_relative_to(C)}
assert len(allowed_external_sources) == 33
assert all(p.suffix == '.ml' and (p.parent == R/'hol-light' or p.parent == R/'verification/logs') for p in allowed_external_sources)
allowlist = read(F/'commit-allowlist.txt', '2c2c66ae16af295c53962f45a6e284b8991b645a7282a134ba4a80032d0e2034').decode().splitlines()
assert len(allowlist) == len(set(allowlist)) == 51
assert len(inventory['packet_files']) == 48 and len(inventory['external_existing_dependencies']) == 49
for group, total in [('packet_files', 'packet_bytes'), ('external_existing_dependencies', 'external_dependency_bytes')]:
    assert sum(row['bytes'] for row in inventory[group].values()) == inventory[total]
    for relative, row in inventory[group].items():
        assert not relative.startswith('/') and '..' not in Path(relative).parts
        assert len(read(R/relative, row['sha256'])) == row['bytes']
assert set(inventory['packet_files']).issubset(allowlist)
for relative in allowlist:
    assert relative in inventory['packet_files'] or relative.startswith(str(F.relative_to(R))+'/')
    read(R/relative)

clock = E/'hol-stage2-generation-clock-source-v4/generation_clock_v4.py'
old = read(E/'hol-stage2-generation-clock-source-v3/generation_clock_v3.py').decode()
new = read(clock, 'e6090cfa6aa60dad61bfe00f4ad33eafa486ae9ec13efa2ae669336b545fb612').decode()
a, b = defs(old), defs(new)
assert set(a).issubset(b)
assert {k for k in a if a[k] != b[k]} == {'produce', 'validate_plan'}
assert set(b)-set(a) == {'_copy_pinned_file', '_materialize_job_evidence', 'late_evidence_records', 'validate_late_evidence_layout'}
instantiator = E/'hol-stage2-full39-instantiation-source-v2/instantiate_full39_v2.py'
ast.parse(read(instantiator, '70ba444b808b61f306caccd8587c8988889d11863437c7f68379dd27dfdb1e0a'))
peers = []
for relative, expected in [
    ('hol-stage2-generation-clock-source-v4/independent-review-v1/review-v1.json', '41429e4159f4a2667a44336746fab2d99b6edbd41b8c3d26a6578a10d00a594a'),
    ('hol-stage2-full39-instantiation-source-v2/independent-review-v1/review-v1.json', 'eb49b3bc892f31eef5fdb2ba5d76119876c6c2560c14500ae52e001a14608c79'),
]:
    path = E/relative; peer = json.loads(read(path, expected))
    assert peer['source_review_passed'] is True
    assert peer['proof_acceptance'] is False and peer['full_port_complete'] is False
    peers.append({'path': str(path), 'sha256': expected})
read(Path(__file__))
record = {'schema': 'hol_stage2_full39_source_chain_root_checkpoint_v2',
          'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'scope': 'Frozen source/metadata inventory and exact clock-function conservation; no operational clearance.',
          'checked_files': checked, 'packet_files': 48, 'packet_bytes': inventory['packet_bytes'],
          'existing_dependencies': 49, 'independent_source_reviews': peers,
          'clock_changed_functions': ['produce', 'validate_plan'],
          'exact_late_evidence_count': 228, 'ordinary_job_count': 39,
          'metadata38_self_reference_excluded_by_evidence_only_partition': True,
          'source_metadata_inventory_verified': True,
          'actual_public_fixed_pin_instantiation_run': False,
          'actual_initial_native_closure_accepted': False, 'actual_generation_run': False,
          'native_payloads_read': False, 'runtime_adapter_activated': False,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
raw = (json.dumps(record, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()
output = C/'hol-stage2-full39-source-chain-root-checkpoint-v2.json'
with output.open('xb') as stream: stream.write(raw)
print(json.dumps({'output': str(output), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_files': len(checked),
                  'packet_files': 48, 'packet_bytes': inventory['packet_bytes'], 'actual_generation_run': False,
                  'full_port_complete': False}, sort_keys=True))
