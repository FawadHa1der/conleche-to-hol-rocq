"""Finite preservation checkpoint; no preparation or proof acceptance."""
import datetime, hashlib, json, os, stat
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
D = E / 'persistent-string-promotion-v13-retry-failure-root-checkpoint-v1'
I = E / 'persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v1'
P = E / 'persistent-string-promotion-v13-retry-capture-actual-preservation-v1'
A = E / 'persistent-string-promotion-boundary-preparation-v11-collection-adapter-v1'
AR = E / 'persistent-string-promotion-v13-retained-collection-root-v1'
checked = {}
def read(p, digest=None, size=None):
    p = Path(p)
    assert p.is_relative_to(R) and p.resolve(strict=True) == p
    before = p.lstat()
    assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= 32 * 2**20
    raw = p.read_bytes()
    assert tuple(getattr(p.lstat(), 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')) == tuple(getattr(before, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')) and len(raw) == before.st_size
    h = hashlib.sha256(raw).hexdigest()
    assert digest is None or h == digest, str(p)
    assert size is None or len(raw) == size, str(p)
    item = {'sha256': h, 'bytes': len(raw)}
    rel = str(p.relative_to(R))
    assert rel not in checked or checked[rel] == item
    checked[rel] = item
    return raw
def obj(p, h):
    return json.loads(read(p, h))
inv = obj(I / 'inventory-v1.json', '79bfcc4bb8661fa12a9026f7e0b3122d5ec64cb0e518efe5b6004beb8638491d')
assert inv['selected_count'] == 133 and inv['selected_bytes'] == 918231
assert inv['missing_or_extra_scoped_untracked_files'] == [] and inv['ignored_scoped_files'] == []
selected = read(I / 'selected-source-files-allowlist-v1.txt', '479647e368c752cc73cc4aa337b404f605faa2f011139105f005532d5f58b988').decode().splitlines()
assert set(selected) == set(inv['selected_files']) and len(selected) == 133
for rel, desc in inv['selected_files'].items():
    read(R / rel, desc['sha256'], desc['bytes'])
manifest = obj(I / 'manifest.json', 'e9b44aa4b139875ef405cea28b703e38d727fab25282136d38e62a449dabe411')
freeze = obj(I / 'freeze.json', 'f8d3d5e287c4d103eadddff47907ae8d92559f7f27640abd4b93a6ee63867f5b')
for desc in manifest['artifacts'].values():
    read(desc['path'], desc['sha256'], desc['bytes'])
own = read(I / 'own-packet-allowlist-v1.txt', '671c7b31165c9d73d54af09e263a73bd5a19660abb5e3233ab3e8165321a80c5').decode().splitlines()
assert len(own) == 15 and set(own) == {str((I / n).relative_to(R)) for n in manifest['own_packet_allowlist']}
for rel in own:
    read(R / rel)
read(I / 'independent-v1/combined-inventory-review-v1.json', '15448a8fd293bc20f1598e46e8a154a5ad021c4b706e3a25ad1f0a8933e235ec')
pres = obj(P / 'inventory.json', '0b1641fe0221aea94dba46b0c03eca358891118e91b6748fceb5f67587932685')
assert pres['file_count'] == 20 and pres['total_bytes'] == 38199290 and pres['failure_metadata_accepted'] is False
for p, desc in pres['artifacts'].items():
    read(p, desc['sha256'], desc['bytes'])
for name in ['inventory.py', 'tool-return.json']:
    read(P / name)
am = obj(A / 'manifest.json', 'ac70c6a928ab70effb952cd4267fcba7a7ee2383cca3bfd19a4bf7f5a010e3a2')
obj(A / 'freeze.json', '8a75002136ce3ccc1b1aaac7ceae4083293abea630c1e5bf15b94abcb4d7a04e')
for p, h in am['offline_checked_files'].items():
    read(p, h)
assert len(am['own_packet_allowlist']) == 22
for rel in am['own_packet_allowlist']:
    read(R / rel)
adapter_call = json.loads(read(AR / 'tool-return.json'))
assert adapter_call['tool'] == 'exec_command' and adapter_call['result']['chunk_id'] == '232f6f' and adapter_call['result']['exit_code'] == 0
assert 'session_id' not in adapter_call['result']
actual = json.loads(adapter_call['result']['output'])
assert actual['tool_invocation_repeated'] is False and actual['actual_full_preparation_accepted'] is False
assert len(actual['fresh_retained_wrappers']) == 4
for p, desc in actual['fresh_retained_wrappers'].items():
    read(p, desc['sha256'], desc['bytes'])
for name in ['review.py', 'source-review-tool-return.json']:
    read(AR / name)
obj(C / 'persistent-string-promotion-v13-retained-collection-adapter-root-source-review-v1.json', '975115775c434a8f06768586b8b91e92c2aa7969906a27f1c267dcfb777f6cda')
for rel in ['verification/CLOUD_HANDOFF.json', 'verification/STATUS.md', 'verification/cloud/CONTINUE.md', 'verification/cloud/PROGRESS.md']:
    read(R / rel)
assert json.loads((R / 'verification/CLOUD_HANDOFF.json').read_bytes())['full_port_complete'] is False
assert json.loads((R / 'verification/RESULTS.json').read_bytes())['full_port_complete'] is False
def save(p, value):
    raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with p.open('xb') as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
    return {'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
inventory = save(D / 'inventory.json', {'schema': 'promotion_v13_retry_failure_root_checkpoint_inventory_v1', 'checked_files': dict(sorted(checked.items())), 'file_count': len(checked), 'total_bytes': sum(x['bytes'] for x in checked.values()), 'proof_acceptance': False, 'full_port_complete': False})
record_path = C / 'persistent-string-promotion-v13-retry-failure-root-checkpoint-v1.json'
record = save(record_path, {'schema': 'promotion_v13_retry_failure_root_checkpoint_v1', 'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'inventory': inventory,
 'scope': 'Reviewed issuer/initial-stage/verifier sources, original actual failed capture, and independently reviewed fresh retained-return wrappers. No failure metadata acceptance or successful preparation.',
 'source_packet_count': 133, 'source_packet_bytes': 918231, 'preserved_actual_session': 85836, 'preserved_actual_exit_code': 1, 'captured_input_count': 15721, 'captured_input_bytes': 1879160269, 'second_pass_and_final_identity_count': 0,
 'fresh_wrapper_actual_chunk': '232f6f', 'original_returns_preserved_unchanged': True, 'new_wrapper_times_are_original_call_return_instants': False,
 'initial_checkpoint_access_time_comparison_failure_preserved': True, 'failure_metadata_acceptance_pending': True, 'actual_full_preparation_accepted': False, 'source_key_repair_and_verifier_active_work_excluded': True, 'ordinary_job_history_changed': False, 'compiler_or_kernel_endpoint_changed': False, 'proof_acceptance': False, 'full_port_complete': False})
paths = set(checked) | {str(p.relative_to(R)) for p in [D / 'seal.py', D / 'seal-v2.py', D / 'inventory.json', D / 'commit-allowlist.txt', D / 'tool-return.json', D / 'tool-return-v2.json', record_path]}
with (D / 'commit-allowlist.txt').open('x') as f:
    f.write('\n'.join(sorted(paths)) + '\n')
print(json.dumps({'root_checkpoint': record, 'checked_count': len(checked), 'checked_bytes': sum(x['bytes'] for x in checked.values()), 'finite_commit_path_count': len(paths), 'failure_metadata_accepted': False, 'full_port_complete': False}, sort_keys=True))
