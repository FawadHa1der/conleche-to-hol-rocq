"""Place four reviewed source files exclusively; this does not run the sources."""
import datetime, hashlib, json, os, stat, sys
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq'); C = R / 'verification/cloud'; E = C / 'evidence'
S = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v2'
O = E / 'persistent-string-promotion-v13-g7-coherent-route-root-v1'
def identity(s): return tuple(getattr(s, 'st_' + k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def read(path, sha):
    p = Path(path); assert p.is_relative_to(R) and p.resolve(strict=True) == p
    before = p.lstat(); assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= 16 * 2**20
    raw = p.read_bytes(); assert identity(p.lstat()) == identity(before) and len(raw) == before.st_size
    assert hashlib.sha256(raw).hexdigest() == sha, str(p)
    return raw
def save(p, raw):
    assert p.is_relative_to(R) and type(raw) is bytes
    p.parent.mkdir(parents=True, exist_ok=True)
    assert p.parent.resolve(strict=True) == p.parent
    with p.open('xb') as f: f.write(raw); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == raw
    return {'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
def encoded(value): return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize == 0
review_path = C / 'persistent-string-promotion-v13-g7-coherent-route-builder-root-source-review-v1.json'
review_sha = 'f8af40445fcffc6d04e186ffc353845fe763e67b6beeeaf09f6e7ab25680188d'
review = json.loads(read(review_path, review_sha))
assert review['issuer'] == 'root' and review['source_review_passed'] is True and review['blocking_findings'] == []
for key in ['actual_targets_written','combined_source_sufficiency_passed','canonical_source_clearance_issued','execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:
    assert review[key] is False
loaded = {p: read(p, h) for p, h in review['checked_files'].items()}
inputs = json.loads(loaded[review['placement_inputs']['path']])
builder = loaded[review['selected_builder']['path']]
metadata = {p: loaded[p] for p in inputs['input_metadata']}
assert len(metadata) == 9 and sum(map(len, metadata.values())) == 991739
ns = {'__name__': 'reviewed_pure_source_builder', '__file__': review['selected_builder']['path']}
exec(compile(builder, review['selected_builder']['path'], 'exec', dont_inherit=True, optimize=0), ns)
derived = ns['build'](metadata)
assert set(derived) == {'files','report'} and set(derived['files']) == set(review['rederived_output_content']) and len(derived['files']) == 4
for path, raw in derived['files'].items():
    assert {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)} == review['rederived_output_content'][path]
    p = Path(path); assert p.is_relative_to(C) and str(p) == path and '..' not in p.parts
    assert not p.exists() and not p.is_symlink(), path
assert sum(map(len, derived['files'].values())) == 751528
for key in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:
    assert derived['report'][key] is False
assert derived['report']['actual_target_placement_record'] is None
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
outputs = {p: save(Path(p), raw) for p, raw in derived['files'].items()}
report_ref = save(O / 'pure-derivation.json', encoded(derived['report']))
record = {'schema': 'promotion_v13_g7_coherent_route_actual_source_generation_v1', 'issuer': 'root',
 'started_utc': started, 'finished_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'builder_root_source_review': {'path': str(review_path), 'sha256': review_sha},
 'selected_builder': review['selected_builder'], 'placement_inputs': review['placement_inputs'],
 'input_metadata': inputs['input_metadata'], 'source_review_metadata_files_rehashed': len(loaded),
 'actual_outputs': outputs, 'pure_derivation': report_ref, 'actual_source_files_written': 4, 'actual_source_bytes_written': 751528,
 'all_old_sources_and_failures_preserved': True, 'output_source_modules_compiled_or_executed': False,
 'canonical_source_clearance_issued': False, 'combined_source_sufficiency_passed': False,
 'full_capture_or_provider_or_proof_executed': False, 'execution_authorization': False, 'runtime_admission': False,
 'proof_acceptance': False, 'full_port_complete': False}
ref = save(O / 'generation.json', encoded(record))
print(json.dumps({'source_generation': ref, 'actual_source_files_written': 4, 'actual_source_bytes_written': 751528, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
