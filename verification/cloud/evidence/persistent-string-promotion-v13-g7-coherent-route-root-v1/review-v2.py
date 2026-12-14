"""Root review of the pure four-source transform, without target placement."""
import datetime, hashlib, json, os, stat
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq'); C = R / 'verification/cloud'; E = C / 'evidence'
S = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v2'
O = E / 'persistent-string-promotion-v13-g7-coherent-route-root-v1'
checked = {}
def identity(s): return tuple(getattr(s, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def read(path, sha, size=None):
    p = Path(path); assert p.is_relative_to(R) and p.resolve(strict=True) == p
    before = p.lstat(); assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= 16 * 2**20
    raw = p.read_bytes(); assert identity(p.lstat()) == identity(before)
    assert len(raw) == before.st_size and (size is None or len(raw) == size) and hashlib.sha256(raw).hexdigest() == sha, str(p)
    assert str(p) not in checked or checked[str(p)] == sha
    checked[str(p)] = sha; return raw
builder = read(S / 'build.draft01.py', '0a0a685ddc4fb03bfeb919e05afa5e5df6a548bbbe472aa969fc014527c8b372', 16707)
inputs = json.loads(read(S / 'placement-inputs.json', 'c0932508e89326de7ad2c5c31dbeb53abb3e56a2142e30082de3f8b9580e6961', 4887))
peerpath = S / 'independent-v1/review-v2.json'
peer = json.loads(read(peerpath, '283af0a698d0077d8f3a6892cd9f7d26efaed09d6252c2d1dfe04c1756c862f3'))
read(S / 'source-manifest.json', '7655bebbc9073f4603d78433ec0396ac27fba00578a28a1fdebedee940022edb')
read(S / 'freeze.json', '677d1e9c3494314207ab1099d705b48099604b92a1217e32b8101ea5836abc7e')
read(S / 'independent-v1/source-manifest.json', 'e672b4be8ac429fb7214969dfd281211ecdb3db346ba50b3b3caa808a2352cdc')
read(S / 'independent-v1/freeze.json', '5e14f875fec0cfd76d65170842fde3d946ac6e9477ccf1ed76fcf2aed162da3a')
assert peer['source_review_passed'] is peer['source_API_review_passed'] is True
assert peer['blocking_findings'] == peer['audit_guard_events'] == []
assert peer['combined_source_sufficiency_passed'] is peer['future_combined_clearance_issued'] is peer['runtime_admission'] is peer['execution_authorization'] is peer['proof_acceptance'] is peer['full_port_complete'] is False
assert peer['builder'] == {**inputs['selected_builder'], 'bytes': 16707}
assert inputs['input_count'] == len(inputs['input_metadata']) == 9 and inputs['input_bytes'] == 991739
metadata = {p: read(p, v['sha256'], v['bytes']) for p, v in inputs['input_metadata'].items()}
assert sum(map(len, metadata.values())) == 991739
ns = {'__name__': 'reviewed_pure_source_builder', '__file__': str(S / 'build.draft01.py')}
exec(compile(builder, str(S / 'build.draft01.py'), 'exec', dont_inherit=True, optimize=0), ns)
derived = ns['build'](metadata)
assert set(derived) == {'files', 'report'} and len(derived['files']) == 4
assert set(derived['files']) == {v['proposed_target_path'] for v in inputs['held_outputs'].values()}
outputs = {}
for role, ref in inputs['held_outputs'].items():
    held = read(ref['path'], ref['sha256'], ref['bytes'])
    assert derived['files'][ref['proposed_target_path']] == held
    outputs[ref['proposed_target_path']] = {'sha256': ref['sha256'], 'bytes': ref['bytes']}
assert sum(v['bytes'] for v in outputs.values()) == 751528
report = derived['report']
assert report['old_source_input_count'] == 892 and report['new_source_input_count'] == 893
assert report['all_old_source_inputs_preserved'] is True and len(report['added_explicit_source_pins']) == 1
assert report['outer_conservation']['unchanged_function_class_count'] == 75 and report['guard_conservation']['unchanged_function_class_count'] == 45
assert report['actual_target_placement_record'] is report['canonical_helper_source_clearance'] is None
assert report['future_combined_root']['sha256'] is report['future_combined_peer']['sha256'] is None
for key in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete','future_combined_or_runtime_clearance_issued','provider_or_source_module_executed']:
    assert report[key] is False
record = {'schema': 'promotion_v13_g7_coherent_route_builder_root_source_review_v1', 'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'source_review_passed': True, 'blocking_findings': [],
 'selected_builder': inputs['selected_builder'], 'placement_inputs': {'path': str(S / 'placement-inputs.json'), 'sha256': 'c0932508e89326de7ad2c5c31dbeb53abb3e56a2142e30082de3f8b9580e6961'},
 'independent_source_review': {'path': str(peerpath), 'sha256': '283af0a698d0077d8f3a6892cd9f7d26efaed09d6252c2d1dfe04c1756c862f3'}, 'checked_files': dict(sorted(checked.items())),
 'rederived_output_content': outputs, 'pure_builder_invoked_by_review': True, 'all_four_held_bytes_rederived_exactly': True,
 'scope': 'Pure source transformation only; nine authenticated metadata buffers, four held output byte buffers. No combined source-map sufficiency, canonical source authority, physical capture, provider, proof or runtime admission.',
 'actual_targets_written': False, 'combined_source_sufficiency_passed': False, 'canonical_source_clearance_issued': False, 'execution_authorization': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}
p = C / 'persistent-string-promotion-v13-g7-coherent-route-builder-root-source-review-v1.json'; raw = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
with p.open('xb') as f: f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_pin_count': len(checked), 'rederived_files': 4, 'rederived_bytes': 751528, 'actual_targets_written': False, 'runtime_admission': False, 'full_port_complete': False}, sort_keys=True))
