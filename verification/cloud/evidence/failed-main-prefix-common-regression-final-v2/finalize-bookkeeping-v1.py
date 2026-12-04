#!/usr/bin/env python3
"""Preserve a post-test wrapper error and correct invocation metadata only."""
import hashlib
import json
import os
from pathlib import Path

base = Path(__file__).parent
cloud = base.parent.parent

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

result_path = base / 'test-results-final-v2.json'
result = json.loads(result_path.read_bytes())
terminal = json.loads((base / 'harness-terminal.json').read_bytes())
invocation = json.loads((base / 'invocation.json').read_bytes())
assert terminal['terminal']['exit_code'] == 1
assert 'IsADirectoryError' in terminal['terminal']['output']
assert result['tests_run'] == 80 and result['successful'] is True
assert not result['failures'] and not result['errors'] and not result['skipped']
assert result['all_source_v1_helper_and_authority_hashes_unchanged'] is True
assert all(sha(cloud / name) == row['sha256'] for name, row in result['after'].items())
assert sha(base / 'unittest-final-v2.log') == result['log_sha256']
record = {
    'schema': 'synthetic_test_harness_bookkeeping_correction_v1',
    'test_results_sha256': sha(result_path),
    'test_log_sha256': result['log_sha256'],
    'terminal_record_sha256': sha(base / 'harness-terminal.json'),
    'original_invocation_record_sha256': sha(base / 'invocation.json'),
    'original_harness_sha256': sha(base / 'run-final-v2.py'),
    'finalizer_sha256': sha(Path(__file__)),
    'tests_run': 80,
    'all_tests_passed': True,
    'wrapper_exit_code': 1,
    'wrapper_exit_was_clean': False,
    'failure_phase': 'After all 80 tests and before/after hash verification succeeded, and after the complete log and result were fsynced and made read-only; the final directory-fsync wrapper incorrectly passed a directory fd to os.fdopen.',
    'test_rerun_performed': False,
    'original_result_log_harness_and_invocation_records_preserved': True,
    'directory_fsync_correction': 'Direct os.open(directory), os.fsync(fd), os.close(fd).',
    'actual_shell_command': terminal['exact_shell_command'],
    'actual_shell_argv_tokens': ['python3', '-I', 'verification/cloud/evidence/failed-main-prefix-common-regression-final-v2/run-final-v2.py'],
    'actual_python_executable_recorded_by_test_process': invocation['actual_python_executable'],
    'incorrect_hardcoded_executable_label_in_original_invocation': invocation['argv'][0],
    'invocation_correction': 'The shell command invoked python3 -I. The original /usr/bin/python3 argv label was hardcoded and is not the observed executable; actual_python_executable records the test process executable.',
    'source_v1_helper_and_authority_hashes_rechecked_unchanged': True,
    'real_proof_tools_executed': False,
    'actual_native_evidence_read': False,
    'actual_preparation': False,
    'proof_acceptance': False,
    'full_port_complete': False,
    'usable_as_origin': False,
}
path = base / 'bookkeeping-correction-v1.json'
with path.open('x') as handle:
    json.dump(record, handle, indent=2, sort_keys=True)
    handle.write('\n')
    handle.flush()
    os.fsync(handle.fileno())
for child in base.iterdir():
    if child.is_file():
        child.chmod(0o444)
        fd = os.open(child, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
fd = os.open(base, os.O_RDONLY | os.O_DIRECTORY)
try:
    os.fsync(fd)
finally:
    os.close(fd)
print(json.dumps({'tests_passed': 80, 'wrapper_exit_code': 1, 'result_sha256': sha(result_path), 'log_sha256': result['log_sha256'], 'bookkeeping_correction_sha256': sha(path), 'terminal_sha256': sha(base / 'harness-terminal.json')}))
