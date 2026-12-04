#!/usr/bin/env python3
"""Four authorized V2 development probes, isolated fake data only."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
CLOUD = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CLOUD))
import copy
import json
import tempfile
import time
from failed_main_prefix_test_support_v2 import fake_only, sha
from test_rocq_failed_main_prefix_v2 import Case, C

OUT = Path(__file__).resolve().parent / 'isolated-rerun'
OUT.mkdir(exist_ok=False)
NAMES = ('rocq_failed_main_prefix_common_v2.py', 'rocq_failed_main_prefix_v2.py',
         'review_rocq_failed_main_prefix_v2.py')
PINS = {name: sha(CLOUD / name) for name in NAMES}
assert PINS[NAMES[0]].startswith('18ec51c6')
assert PINS[NAMES[1]].startswith('01da55d5')
assert PINS[NAMES[2]].startswith('f07')
assert sys.flags.isolated == 1
results = []
started = time.monotonic()

def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

with tempfile.TemporaryDirectory(prefix='fake-v2-isolated-numeric-') as temporary, fake_only():
    case = Case(Path(temporary))
    initial = case.run()
    if initial['status'] != 'new_closed_prefix_recursive_kernel_passed':
        raise RuntimeError(initial.get('exception'))
    save(OUT / 'baseline-report.json', case.audit())
    result_path = case.build / 'failed-main-prefix-result.json'
    baseline = C.ext.read(result_path)
    receipt_path = Path(baseline['commands'][-1]['receipt'])
    attempt = receipt_path.parent
    post_path = case.build / 'environment-results/recursive_kernel.json'
    preserved = {path: (path.read_bytes(), path.stat().st_mode & 0o777)
                 for path in (result_path, post_path, *attempt.iterdir())}
    changes = [
        ('request_only_timeout_float', lambda receipt, request: request['policy'].update(timeout_seconds=3600.0)),
        ('request_only_rss_float', lambda receipt, request: request['policy'].update(rss_cap_bytes=float(16 * C.GIB))),
        ('paired_timeout_float', lambda receipt, request: (receipt['policy'].update(timeout_seconds=3600.0), request['policy'].update(timeout_seconds=3600.0))),
        ('terminal_duration_over_cap', lambda receipt, request: receipt.update(elapsed_seconds=3601.0)),
    ]
    for label, change in changes:
        assert {name: sha(CLOUD / name) for name in NAMES} == PINS
        receipt = C.ext.read(receipt_path)
        request = C.ext.read(attempt / 'request.json')
        change(receipt, request)
        case.fixture.put(attempt / 'request.json', request)
        receipt['evidence_files'] = {path.name: sha(path) for path in attempt.iterdir() if path != receipt_path}
        case.fixture.put(receipt_path, receipt)
        result = copy.deepcopy(baseline)
        result['commands'][-1]['receipt_sha256'] = sha(receipt_path)
        post = C.ext.read(post_path)
        post['receipt_sha256'] = sha(receipt_path)
        case.fixture.put(post_path, post)
        case.fixture.put(result_path, result)
        directory = OUT / label
        directory.mkdir()
        for name, value in [('request.json', request), ('receipt.json', receipt),
                            ('result.json', result), ('post.json', post)]:
            save(directory / name, value)
        observation = {'label': label, 'expected_rejection': True}
        try:
            report = case.audit()
            observation.update(accepted=True, status=report['status'])
            save(directory / 'audit-report.json', report)
        except Exception as exc:
            observation.update(accepted=False, exception=type(exc).__name__ + ': ' + str(exc))
        results.append(observation)
        save(directory / 'observation.json', observation)
        print(json.dumps(observation), flush=True)
        for path, (data, mode) in preserved.items():
            path.chmod(0o600)
            path.write_bytes(data)
            path.chmod(mode)

record = {'schema': 'failed_prefix_v2_numeric_development_diagnostic_v1',
          'source_pins_before': PINS, 'source_pins_after': {name: sha(CLOUD / name) for name in NAMES},
          'isolated_python': sys.flags.isolated == 1, 'elapsed_seconds': time.monotonic() - started,
          'cases': results, 'proof_acceptance': False, 'full_port_complete': False,
          'usable_as_origin': False, 'actual_proof_process_started': False,
          'actual_native_build_or_prefix_read': False, 'proof_lock_acquired': False}
save(OUT / 'diagnostic-results.json', record)
print(json.dumps({'summary': str(OUT / 'diagnostic-results.json'),
                  'sha256': sha(OUT / 'diagnostic-results.json'),
                  'elapsed_seconds': record['elapsed_seconds'], 'cases': results}, indent=2))
