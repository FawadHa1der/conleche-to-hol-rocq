import hashlib
import json
import stat
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
A = C / 'evidence/persistent-string-promotion-v13-combined-map-sufficiency-source-audit-v1'
P = A / 'guard-current-source-peer-v1'
CAP = 16 * 1024 * 1024

def raw(path):
    path = Path(path)
    assert path.is_absolute() and path.is_relative_to(C)
    assert path.suffix in ('.json', '.py', '.md', '.txt')
    s = path.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink == 1 and s.st_size <= CAP
    b = path.read_bytes()
    assert len(b) == s.st_size
    return b

def pin(path):
    b = raw(path)
    return {'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}

def doc(path):
    return json.loads(raw(path))

def put(path, value):
    b = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as f:
        f.write(b)

assert pin(A / 'review.json')['sha256'] == '6766757f8285a1826653c50490bf70303af98db76796656009dc1b1a709648d4'
review = doc(A / 'review.json')
assert review['audit_passed'] is True and review['check_count'] == 1250
assert review['blocking_findings'] == []
assert review['additional_pairs_required_in_new_combined_map_by_audited_readers'] == {}
assert review['conditional_combined_map_count'] == 901 and review['future_peer_hash'] is None
assert len(review['checked_source_metadata']) == 28
for p, expected in review['checked_source_metadata'].items():
    assert pin(p) == expected, p
for name, sha in {
    'review.json': '0d5b5747e28b91763366543101fd3df46ec0d63a4b26d8b3a3f6b85487e31415',
    'manifest.json': 'dda7c19ce284b253e4f41f6f3902a3da52dd8b0dd3419fc3244c9ed169e6044b',
    'freeze.json': 'e59443aa67b074ec5b7a5c9d18dc45734efc131ad46d5fdbcd3517ad268462bd',
}.items():
    assert pin(P / name)['sha256'] == sha
peer_manifest = doc(P / 'manifest.json')
for p, expected in peer_manifest['analysis_files'].items():
    assert pin(p) == expected, p
assert doc(A / 'check-tool-return.json')['exit_code'] == 0
own = ['analyze.py', 'analyze-v2.py', 'review.json', 'failed-audit01-tool-return.json',
       'INSPECTION_FAILURES.md', 'check-tool-return.json', 'README.md', 'seal.py',
       'commit-allowlist.txt', 'manifest.json', 'freeze.json', 'seal-tool-return.json']
peer_paths = peer_manifest['own_added_file_allowlist']
assert len(peer_paths) == 11 and len(set(peer_paths)) == 11
assert all((R / p).parent == P for p in peer_paths)
paths = sorted([str((A / n).relative_to(R)) for n in own] + peer_paths)
assert len(paths) == 23 and len(set(paths)) == 23
with (A / 'commit-allowlist.txt').open('x') as f:
    f.write('\n'.join(paths) + '\n')
excluded = {'manifest.json', 'freeze.json', 'seal-tool-return.json'}
own_pins = {str(A / n): pin(A / n) for n in own if n not in excluded}
peer_pins = {str(R / p): pin(R / p) for p in peer_paths}
manifest = {
    'schema': 'promotion_v13_combined_map_sufficiency_source_audit_manifest_v1',
    'scope': 'Conditional new combined-map membership only; no source authority issuance, physical selection census, runtime or proof acceptance.',
    'own_analysis_files': own_pins,
    'independent_guard_current_source_packet': peer_pins,
    'authenticated_source_metadata': review['checked_source_metadata'],
    'own_added_file_allowlist': paths,
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
put(A / 'manifest.json', manifest)
put(A / 'freeze.json', {
    'schema': 'promotion_v13_combined_map_sufficiency_source_audit_freeze_v1',
    'review': {'path': str(A / 'review.json'), **pin(A / 'review.json')},
    'manifest': {'path': str(A / 'manifest.json'), **pin(A / 'manifest.json')},
    'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
print(json.dumps({'sealed': True, 'allowlist_paths': len(paths),
    'manifest': pin(A / 'manifest.json'), 'freeze': pin(A / 'freeze.json'),
    'allowlist': pin(A / 'commit-allowlist.txt'),
    'physical_payload_reads': False, 'runtime_admission': False,
    'full_port_complete': False}, sort_keys=True))
