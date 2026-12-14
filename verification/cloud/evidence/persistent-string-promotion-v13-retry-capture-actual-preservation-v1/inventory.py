"""Preserve actual retry failure artifacts; this issues no acceptance."""
import datetime, hashlib, json, os, stat
from pathlib import Path
R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
O = E / 'persistent-string-promotion-v13-retry-capture-actual-preservation-v1'
L = E / 'persistent-string-promotion-boundary-preparation-root-launch-v11'
A = E / 'persistent-string-promotion-boundary-preparation-v11'
expected = {
 L: set('command-request.json confirm-preparation.py dispatch-review-tool-return.json issue-request.py issue-tool-return.json poll-001.json poll-002.json resource-observation.json start.json tool-terminal-collection.json writer-quiescence-tool-return.json writer-quiescence.json'.split()),
 A: set('checked-input-refs.json declared-input-refs.json first-pass.jsonl input-inventory.json metadata-capture.json outcome.json source-arguments.json'.split()),
}
pins = {}
for d, names in expected.items():
    assert {p.name for p in d.iterdir()} == names, str(d)
    for name in sorted(names):
        p = d / name
        before = p.lstat()
        assert stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and p.resolve(strict=True) == p
        raw = p.read_bytes()
        assert p.lstat() == before and len(raw) == before.st_size
        pins[str(p)] = {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
request = C / 'persistent-string-promotion-boundary-preparation-root-disposition-v11.json'
raw = request.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'deb5e4bcb40d4ad7ed8e3148411d3d4b3d0f121c641fe648e748ae0159172e5d'
pins[str(request)] = {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
assert pins[str(L / 'tool-terminal-collection.json')]['sha256'] == 'e05b86759fcae1af74df7359c6bd989a1f60b4566b03d2ef585da1da69e05445'
assert pins[str(A / 'outcome.json')]['sha256'] == 'd4fb63171b388be126092f73e59b0eb6adf84ce8a370e2623c415b447dddad39'
collection = json.loads((L / 'tool-terminal-collection.json').read_bytes())
outcome = json.loads((A / 'outcome.json').read_bytes())
calls = [collection['start'], *collection['collections']]
assert [x['tool_result']['chunk_id'] for x in calls] == ['6441dd', '29201f', 'f02e9f']
assert collection['session_id'] == 85836 and collection['tool_result']['exit_code'] == 1
assert ''.join(x['tool_result']['output'] for x in calls).encode() == (A / 'outcome.json').read_bytes()
for name in ['proof_acceptance', 'full_port_complete', 'full_production_prepare_returned', 'fixed_outputs_complete', 'gate_issued', 'compiler_launch_authorized']:
    assert outcome[name] is False
assert outcome['captured_input_count'] == 15721 and outcome['captured_input_bytes'] == 1879160269
assert outcome['second_full_read_count'] == outcome['final_identity_check_count'] == 0
assert outcome['error'] == {'message': "'source_root'", 'type': 'KeyError'}
record = {'schema': 'promotion_v13_retry_capture_actual_failure_preservation_v1',
 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'issuer': 'root',
 'artifacts': dict(sorted(pins.items())), 'file_count': len(pins), 'total_bytes': sum(x['bytes'] for x in pins.values()),
 'actual_session': 85836, 'actual_chunks': ['6441dd', '29201f', 'f02e9f'], 'actual_exit_code': 1,
 'exact_stdout_matches_persisted_failure_outcome': True,
 'observed_input_count': 15721, 'observed_input_bytes': 1879160269,
 'observed_second_pass_and_final_identity_count': 0,
 'original_clock_form_collection_wrappers_preserved': True,
 'wrapper_utc_schema_adapter_and_independent_failure_review_pending': True,
 'failure_metadata_accepted': False, 'actual_full_preparation_accepted': False,
 'current_process_absence_observed': False, 'ordinary_job_history_changed': False,
 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
raw = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
p = O / 'inventory.json'
with p.open('xb') as f:
    f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({'path': str(p), 'sha256': hashlib.sha256(raw).hexdigest(), 'file_count': len(pins), 'total_bytes': record['total_bytes'], 'failure_metadata_accepted': False, 'full_port_complete': False}, sort_keys=True))
