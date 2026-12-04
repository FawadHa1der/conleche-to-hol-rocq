#!/usr/bin/env python3
"""Independent synthetic-only review of the frozen failed-Main prefix V1."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
import copy
import hashlib
import json
import tempfile
from unittest.mock import patch

CLOUD = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CLOUD))
from failed_main_prefix_test_support import fake_only, sha
from test_rocq_failed_main_prefix import Case, C, producer, reviewer

OUT = CLOUD / 'evidence/failed-main-prefix-independent-source-v1'
OUT.mkdir(exist_ok=False)
FROZEN = {
    'rocq_failed_main_prefix_common.py': 'c511f163d98d4df7a74b776bb74f8270f173cd93af5d29b588c60fdaf755983b',
    'rocq_failed_main_prefix.py': '1f883642c2c8c4c12b06296066cda634a1251ae6797b28ae48d04c000b690289',
    'review_rocq_failed_main_prefix.py': 'b9bec8723e0c9cea1e58aa68c98c1dcaa5365631d63245e92ef299180b565c66',
}
for name, expected in FROZEN.items():
    if sha(CLOUD / name) != expected:
        raise RuntimeError('frozen review source changed: ' + name)

def put(path, row):
    if path.exists():
        path.chmod(0o644)
    path.write_text(json.dumps(row, indent=2, sort_keys=True) + '\n')

results = []
def record(label, expected_reject, action):
    try:
        outcome = action()
        row = {'label': label, 'expected_reject': expected_reject, 'accepted': True,
               'status': outcome.get('status') if type(outcome) is dict else None}
    except Exception as exc:
        row = {'label': label, 'expected_reject': expected_reject, 'accepted': False,
               'exception': type(exc).__name__ + ': ' + str(exc)}
    results.append(row)
    put(OUT / 'results-in-progress.json', results)
    print(json.dumps(row), flush=True)

with tempfile.TemporaryDirectory(prefix='independent-failed-main-v1-') as temporary, fake_only():
    case = Case(Path(temporary))
    initial = case.run()
    if initial['status'] != 'new_closed_prefix_recursive_kernel_passed':
        raise RuntimeError(initial.get('exception'))
    record('baseline_completed_fake_readonly', False, case.audit)
    result_path = case.build / 'failed-main-prefix-result.json'
    base_result = C.ext.read(result_path)
    receipt_path = Path(base_result['commands'][-1]['receipt'])
    attempt = receipt_path.parent
    postpath = case.build / 'environment-results/recursive_kernel.json'
    preserved = {p: p.read_bytes() for p in (result_path, postpath, *attempt.iterdir())}

    mutations = [
        ('new_receipt_schema_boolean', lambda receipt, request: receipt.update(schema=True)),
        ('new_receipt_schema_float', lambda receipt, request: receipt.update(schema=1.0)),
        ('new_request_schema_wrong', lambda receipt, request: request.update(schema='wrong')),
        ('new_receipt_scope_wrong', lambda receipt, request: receipt.update(scope='proof accepted')),
        ('new_request_scope_wrong', lambda receipt, request: request.update(scope='proof accepted')),
        ('new_request_status_completed', lambda receipt, request: request.update(status='command_passed_not_proof_accepted')),
        ('new_request_exit_boolean', lambda receipt, request: request.update(exit_code=False)),
        ('new_request_failure_present', lambda receipt, request: request.update(failure='unobserved startup failure')),
        ('new_receipt_started_mismatch', lambda receipt, request: receipt.update(started_utc='2099-01-01T00:00:00+00:00')),
        ('new_receipt_missing_schema', lambda receipt, request: receipt.pop('schema')),
        ('new_request_unknown_field', lambda receipt, request: request.update(unapproved_metadata='new field')),
        ('new_receipt_unknown_field', lambda receipt, request: receipt.update(unapproved_metadata='new field')),
        ('new_extra_raw_evidence', lambda receipt, request: (attempt / 'unlisted.raw').write_text('extra raw evidence')),
        ('new_exit_boolean_rejected', lambda receipt, request: receipt.update(exit_code=False)),
        ('new_policy_boolean_rss_rejected', lambda receipt, request: (receipt['policy'].update(rss_cap_bytes=True), request['policy'].update(rss_cap_bytes=True))),
    ]
    for label, mutation in mutations:
        receipt = C.ext.read(receipt_path)
        request = C.ext.read(attempt / 'request.json')
        mutation(receipt, request)
        put(attempt / 'request.json', request)
        receipt['evidence_files'] = {p.name: sha(p) for p in attempt.iterdir() if p != receipt_path}
        put(receipt_path, receipt)
        result = copy.deepcopy(base_result)
        result['commands'][-1]['receipt_sha256'] = sha(receipt_path)
        post = C.ext.read(postpath)
        post['receipt_sha256'] = sha(receipt_path)
        put(postpath, post); put(result_path, result)
        casepath = OUT / label; casepath.mkdir()
        for name, row in [('receipt.json', receipt), ('request.json', request), ('result.json', result), ('post.json', post)]:
            put(casepath / name, row)
        record(label, True, case.audit)
        for path in attempt.iterdir():
            if path not in preserved:
                path.unlink()
        for path, value in preserved.items():
            path.chmod(0o644); path.write_bytes(value)

put(OUT / 'results.json', {'source_sha256': FROZEN, 'cases': results,
    'real_jobs_executed': False, 'actual_proof_or_prefix_read': False,
    'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False})
