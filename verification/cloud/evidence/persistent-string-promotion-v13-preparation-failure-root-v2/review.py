"""Clear the exact bounded failure verifier; actual validation is a separate call."""
import ast, datetime, hashlib, json, os
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq'); C = R / 'verification/cloud'; E = C / 'evidence'
D = E / 'persistent-string-promotion-v13-preparation-failure-verifier-source-v2'
O = E / 'persistent-string-promotion-v13-preparation-failure-root-v2'
pins = {
 D / 'validate_failure.draft02.py': '95e889cf96301299c6eb8dacb45385074bcc17daa9661e05abc48000eea0f569',
 D / 'INPUTS.draft02.json': '992789f13ac60101ec928a7cfec582ddb2814cf0395a0d978eef65e1aaae9219',
 D / 'actual-schema-delta-v2/review.json': 'fe200c3b1c7552bca4b27e025f03ebb7caf1492d3b27ceaa89e3b9930851fe39',
 D / 'final-review.json': '74b8bd629f213aec8e10168744c40a884d6b02e60439c240c24532b8fc37b41d',
 D / 'manifest.json': '87200864380684950d74e4d656dd9d1393e8a8e24cb45aaa1435b4ec402f71c5',
 D / 'freeze.json': '083ce1564dafa3ae0e9b9e6fd814f6c080176f1147b52edbc0f1c106f66b813f',
 D / 'validate_failure.draft01.py': 'bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee',
 O / 'source-review-findings-v1.json': 'db27a1f9cf5b19bb56dc1ed47ef450669498c4c43224ad2bd6713cbb2178230e',
}
buffers = {}
for p, h in pins.items():
    raw = p.read_bytes(); assert len(raw) <= 1024 * 1024 and hashlib.sha256(raw).hexdigest() == h, str(p)
    buffers[p] = raw
peer = json.loads(buffers[D / 'actual-schema-delta-v2/review.json'])
assert peer['source_review_passed'] is True and peer['blocking_findings'] == peer['forbidden_call_attempts'] == peer['literal_access_missing'] == []
assert peer['check_count'] == 120 and peer['semantic_rejection_count'] == 37
assert peer['selected_source'] == {'path': str(D / 'validate_failure.draft02.py'), 'sha256': pins[D / 'validate_failure.draft02.py'], 'bytes': 25574}
config = json.loads(buffers[D / 'INPUTS.draft02.json'])
assert len(config['refs']) == len({r['path'] for r in config['refs'].values()}) == 34
assert sum(r['bytes'] for r in config['refs'].values()) == 41697320
assert all(0 <= r['bytes'] <= 16 * 2**20 and Path(r['path']).is_relative_to(C) for r in config['refs'].values())
assert config['future_root_failure_record'] == str(C / 'persistent-string-promotion-boundary-preparation-root-failure-disposition-v11.json')
assert config['expected_session'] == 85836 and config['expected_exit_code'] == 1 and config['expected_error'] == {'type': 'KeyError', 'message': "'source_root'"}
assert config['execution_authorization'] is config['proof_acceptance'] is config['full_port_complete'] is config['output_absence_check_permitted'] is False
def bodies(raw):
    text = raw.decode(); return {n.name: ast.get_source_segment(text, n) for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef)}
old = bodies(buffers[D / 'validate_failure.draft01.py']); new = bodies(buffers[D / 'validate_failure.draft02.py'])
assert set(old) == set(new)
assert {n for n in old if old[n] != new[n]} == {'validate_documents', 'main'}
assert len(peer['unchanged_function_bodies']) == 16 and all(old[n] == new[n] for n in peer['unchanged_function_bodies'])
record = {'schema': 'promotion_v13_failure_verifier_root_source_review_v2', 'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'source_review_passed': True, 'blocking_findings': [],
 'checked_files': {str(p): h for p, h in pins.items()}, 'selected_source': peer['selected_source'], 'metadata_input_count': 34, 'metadata_input_bytes': 41697320,
 'root_draft01_findings_resolved_by_exact_actual_schemas': True, 'historical_full11_helper_reader_recollection_and_metadata_functions_conserved': True,
 'scope': 'Bounded metadata validation of actual failed session85836 and fresh wrappers joined to original returns. No payload reread, output/process absence scan, successful preparation or proof acceptance.',
 'actual_validator_invoked_by_this_review': False, 'failure_metadata_review_passed': False, 'actual_full_preparation_accepted': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
p = C / 'persistent-string-promotion-v13-preparation-failure-verifier-root-source-review-v2.json'; raw = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
with p.open('xb') as f: f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'source_review_passed': True, 'failure_metadata_review_passed': False, 'full_port_complete': False}, sort_keys=True))
