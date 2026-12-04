#!/usr/bin/env python3
import sys
sys.dont_write_bytecode = True
import hashlib
import importlib
import json
import os
from pathlib import Path
import stat
import time
import unittest

CLOUD = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = Path(__file__).parent
FREEZE = CLOUD / 'evidence/failed-main-prefix-candidate-v2/source-freeze.json'
FREEZE_SHA = '3c23921b86ae81da5fa52091161e3611a9b04a701f59a459784673412a639665'
NAMES = ['test_rocq_failed_main_prefix_common_v2', 'test_rocq_failed_main_prefix_resources_v2', 'test_rocq_failed_main_prefix_regressions_v2']

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def save(name, value):
    path = OUT / name
    with path.open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')
        handle.flush()
        os.fsync(handle.fileno())
    return digest(path)

assert sys.flags.isolated == 1
assert digest(FREEZE) == FREEZE_SHA
freeze = json.loads(FREEZE.read_bytes())
expected = {}
for group in ('sources', 'preserved_v1_sources', 'preserved_helpers', 'preserved_diagnostics_and_authority'):
    for relative, expected_sha in freeze[group].items():
        if relative in expected:
            assert expected[relative] == expected_sha
        expected[relative] = expected_sha

def capture():
    return {relative: {'sha256': digest(CLOUD / relative), 'mode': stat.S_IMODE((CLOUD / relative).stat().st_mode)} for relative in sorted(expected)}

before = capture()
assert all(before[name]['sha256'] == expected_sha for name, expected_sha in expected.items())
assert all(before[name]['mode'] == 0o444 for name in freeze['sources'])
save('before.json', {'freeze_sha256': FREEZE_SHA, 'files': before})
invocation = ['/usr/bin/python3', '-I', str(Path(__file__).resolve())]
save('invocation.json', {'argv': invocation, 'actual_python_executable': sys.executable, 'cwd': os.getcwd(), 'isolated': sys.flags.isolated, 'dont_write_bytecode': sys.dont_write_bytecode, 'source_path_added': str(CLOUD), 'modules': NAMES, 'expected_tests': 80, 'real_proof_tools_executed': False, 'actual_native_evidence_read': False, 'actual_preparation': False, 'proof_acceptance': False, 'full_port_complete': False})
sys.path.insert(0, str(CLOUD))
suite = unittest.TestSuite()
counts = {}
for name in NAMES:
    module = importlib.import_module(name)
    selected = unittest.defaultTestLoader.loadTestsFromModule(module)
    counts[name] = selected.countTestCases()
    suite.addTests(selected)
assert counts == {NAMES[0]: 23, NAMES[1]: 21, NAMES[2]: 36}, counts
started = time.monotonic()
with (OUT / 'unittest-final-v2.log').open('x') as log:
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    log.flush()
    os.fsync(log.fileno())
elapsed = time.monotonic() - started
after = capture()
unchanged = before == after and digest(FREEZE) == FREEZE_SHA
record = {'schema': 'failed_main_prefix_common_resource_regression_test_results_v2', 'freeze_sha256': FREEZE_SHA, 'modules': counts, 'tests_run': result.testsRun, 'successful': result.wasSuccessful(), 'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures], 'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors], 'skipped': [{'test': str(test), 'reason': reason} for test, reason in result.skipped], 'elapsed_seconds': elapsed, 'before': before, 'after': after, 'all_source_v1_helper_and_authority_hashes_unchanged': unchanged, 'log_sha256': digest(OUT / 'unittest-final-v2.log'), 'invocation_sha256': digest(OUT / 'invocation.json'), 'harness_sha256': digest(Path(__file__)), 'guard_scope': 'Existing fake_only and read-only blockers retained by all fixtures; isolated interpreter, synthetic temporary data only.', 'real_proof_tools_executed': False, 'actual_native_evidence_read': False, 'actual_preparation': False, 'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}
result_sha = save('test-results-final-v2.json', record)
for path in OUT.iterdir():
    if path.is_file():
        path.chmod(0o444)
with os.fdopen(os.open(OUT, os.O_RDONLY), 'rb') as handle:
    os.fsync(handle.fileno())
print(json.dumps({'tests_run': result.testsRun, 'successful': result.wasSuccessful(), 'failures': len(result.failures), 'errors': len(result.errors), 'elapsed_seconds': elapsed, 'hashes_unchanged': unchanged, 'result_sha256': result_sha, 'log_sha256': record['log_sha256']}), flush=True)
raise SystemExit(0 if result.wasSuccessful() and result.testsRun == 80 and unchanged else 1)
