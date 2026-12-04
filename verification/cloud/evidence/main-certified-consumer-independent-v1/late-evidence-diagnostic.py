#!/usr/bin/env python3
"""Fake-only terminal evidence mutation diagnostic; no actual Main access."""
import sys
sys.dont_write_bytecode = True
import contextlib
import fcntl
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))

def native_guard(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        name = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if Path(name).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence forbidden')
sys.addaudithook(native_guard)

import rocq_extend_main_certified_v1 as candidate
from test_rocq_extend_main_certified_v1 import ConsumerCase

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

freeze = C / 'evidence/main-certified-consumer-source-v1/source-freeze.json'
assert sha(freeze) == 'a49863e0f38355eee7ed536f7c003aa8fb80dae59f9c99df6681d26e3eb107fe'
manifest = json.loads(freeze.read_text())
pins = {name: row['sha256'] for name, row in manifest['files'].items()}
pins.update(manifest['pinned_helpers_unchanged'])
pins.update(manifest['other_preserved_sources_unchanged'])
assert all(sha(C / name) == digest for name, digest in pins.items())
observations = []

class LateEvidence(unittest.TestCase):
    def run_case(self, mode):
        with tempfile.TemporaryDirectory(prefix='independent-fake-certified-main-') as tmp:
            c = ConsumerCase(Path(tmp))
            original = candidate.review.check_receipt
            kernel_calls = 0
            changed = {}
            def checked(audit, ref, command, cwd, *args, **kwargs):
                nonlocal kernel_calls
                value = original(audit, ref, command, cwd, *args, **kwargs)
                if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                    kernel_calls += 1
                    if kernel_calls == 2:
                        # This is the final current-build kernel receipt check,
                        # after closure_guard has checked all earlier attempts.
                        if mode == 'compiler_log':
                            marker = candidate.ext.read(c.build / 'compiled/FixtureD.json')
                            attempt = Path(marker['receipt']).parent
                            receipt = candidate.ext.read(attempt / 'receipt.json')
                            log = attempt / 'command.log'
                            changed.update(before=sha(log), receipt_log_hash=receipt['evidence_files']['command.log'])
                            log.write_bytes(log.read_bytes() + b'PERSISTENT LATE SYNTHETIC TAMPER\n')
                            changed['after'] = sha(log)
                        elif mode == 'unexpected_attempt':
                            unexpected = c.build / 'evidence/unlisted-late-attempt'
                            unexpected.mkdir()
                            changed['extra_directory_exists'] = unexpected.is_dir()
                        else:
                            raise AssertionError(mode)
                return value
            with patch.object(candidate.review, 'check_receipt', side_effect=checked):
                result = c.run()
            self.assertEqual(kernel_calls, 2)
            self.assertEqual(result['status'], 'certified_main_extension_recursive_kernel_check_passed')
            self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], result['status'])
            if mode == 'compiler_log':
                self.assertEqual(changed['before'], changed['receipt_log_hash'])
                self.assertNotEqual(changed['after'], changed['receipt_log_hash'])
            else:
                actual = set((c.build / 'evidence').iterdir())
                expected = {Path(row['receipt']).parent for row in result['commands']}
                self.assertEqual(actual - expected, {c.build / 'evidence/unlisted-late-attempt'})
            observations.append({'mutation': mode,
                'point': 'after original final current-build kernel check_receipt returns; before its Audit.recheck and immutable_guard',
                'accepted_status': result['status'], 'persistent_mismatch': changed,
                'final_result_published': True, 'proof_acceptance': False, 'full_port_complete': False})

    def test_late_compiler_log_mutation_is_currently_accepted(self):
        self.run_case('compiler_log')

    def test_late_unlisted_attempt_directory_is_currently_accepted(self):
        self.run_case('unexpected_attempt')

started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real runner forbidden')))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(LateEvidence)
    with (E / 'diagnostic-tests.log').open('x') as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
assert all(sha(C / name) == digest for name, digest in pins.items())
report = {'schema': 'certified_main_independent_late_evidence_diagnostic_v1',
    'status': 'blocking_counterexamples_reproduced' if result.wasSuccessful() else 'diagnostic_failed',
    'tests': result.testsRun, 'elapsed_seconds': time.monotonic() - started,
    'failures': len(result.failures), 'errors': len(result.errors), 'observations': observations,
    'source_sha256': pins, 'script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'diagnostic-tests.log'),
    'actual_main_evidence_read': False, 'actual_certificate_issued': False,
    'actual_consumer_authorization_created': False, 'compiler_or_kernel_executed': False,
    'proof_lock_acquired': False, 'temporary_fake_fixtures_only': True,
    'proof_acceptance': False, 'full_port_complete': False}
with (E / 'diagnostic.json').open('x') as stream:
    json.dump(report, stream, indent=2); stream.write('\n')
print(json.dumps({key: report[key] for key in ('status', 'tests', 'elapsed_seconds', 'failures', 'errors', 'observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
