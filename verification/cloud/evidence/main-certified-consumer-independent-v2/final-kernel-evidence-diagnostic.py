#!/usr/bin/env python3
"""Synthetic final-kernel evidence scope checks, including exact v1 regressions."""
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
        value = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if Path(value).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main evidence forbidden')
sys.addaudithook(native_guard)
import rocq_extend_main_certified_v2 as candidate
from test_rocq_extend_main_certified_v2 import ConsumerCase
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
freeze = C / 'evidence/main-certified-consumer-source-v2/source-freeze.json'
assert sha(freeze) == 'ad6399dee70f45038864ddb8c47c6031512cf4b6ad6ced49be966a12d97a6b41'
manifest = json.loads(freeze.read_text())
pins = {name: row['sha256'] for name, row in manifest['files'].items()}
pins.update(manifest['pinned_helpers_unchanged'])
old = json.loads((C / 'evidence/main-certified-consumer-source-v1/source-freeze.json').read_text())
pins.update({name: row['sha256'] for name, row in old['files'].items()})
pins.update(old['other_preserved_sources_unchanged'])
assert all(sha(C / name) == digest for name, digest in pins.items())
observations = []

class FinalKernel(unittest.TestCase):
    def case(self):
        temp = tempfile.TemporaryDirectory(prefix='independent-v2-certified-main-')
        self.addCleanup(temp.cleanup)
        return ConsumerCase(Path(temp.name))

    def old_failure(self, mode):
        c = self.case(); original = candidate.review.check_receipt; calls = 0; injected = False
        def checked(audit, ref, command, cwd, *args, **kwargs):
            nonlocal calls, injected
            result = original(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                calls += 1
                if calls == 2:
                    if mode == 'compiler_log':
                        marker = candidate.ext.read(c.build / 'compiled/FixtureD.json')
                        log = Path(marker['receipt']).parent / 'command.log'
                        log.write_bytes(log.read_bytes() + b'PERSISTENT LATE SYNTHETIC TAMPER\n')
                    else:
                        (c.build / 'evidence/unlisted-late-attempt').mkdir()
                    injected = True
            return result
        with patch.object(candidate.review, 'check_receipt', side_effect=checked):
            with self.assertRaises(RuntimeError): c.run()
        self.assertEqual(calls, 2); self.assertTrue(injected)
        self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], 'not_passed')
        observations.append({'case': 'old_' + mode, 'rejected': True})

    def test_exact_old_compiler_log_counterexample_now_rejected(self): self.old_failure('compiler_log')
    def test_exact_old_extra_attempt_counterexample_now_rejected(self): self.old_failure('unexpected_attempt')

    def kernel_failure(self, mode):
        c = self.case()
        original_check = candidate.review.check_receipt
        original_recheck = candidate.review.Audit.recheck
        calls = 0; final_audit = None; final_attempt = None; injected = False; changed = {}
        def checked(audit, ref, command, cwd, *args, **kwargs):
            nonlocal calls, final_audit, final_attempt
            value = original_check(audit, ref, command, cwd, *args, **kwargs)
            if Path(cwd) == c.build and Path(command[0]).name == 'coqchk':
                calls += 1
                if calls == 2:
                    final_audit, final_attempt = audit, Path(ref['receipt']).parent
            return value
        def rechecked(audit):
            nonlocal injected
            value = original_recheck(audit)
            if audit is final_audit and not injected:
                # After the final kernel-only observer has rechecked itself,
                # before immutable_guard and completed_closure.recheck execute.
                if mode == 'kernel_log':
                    log = final_attempt / 'command.log'
                    receipt = candidate.ext.read(final_attempt / 'receipt.json')
                    changed.update(before=sha(log), receipt_hash=receipt['evidence_files']['command.log'])
                    log.write_bytes(log.read_bytes() + b'PERSISTENT LATE KERNEL LOG TAMPER\n')
                    changed['after'] = sha(log)
                else:
                    extra = final_attempt / 'unlisted-late-raw-evidence.txt'
                    extra.write_text('UNLISTED SYNTHETIC RAW FILE\n')
                    changed['extra_raw_file_exists'] = extra.is_file()
                injected = True
            return value
        with patch.object(candidate.review, 'check_receipt', side_effect=checked), \
             patch.object(candidate.review.Audit, 'recheck', new=rechecked):
            result = c.run()
        self.assertEqual(calls, 2); self.assertTrue(injected)
        self.assertEqual(result['status'], 'certified_main_extension_recursive_kernel_check_passed')
        self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], result['status'])
        if mode == 'kernel_log':
            self.assertEqual(changed['before'], changed['receipt_hash'])
            self.assertNotEqual(changed['after'], changed['receipt_hash'])
        else:
            receipt = candidate.ext.read(final_attempt / 'receipt.json')
            expected = {final_attempt / 'receipt.json', *(final_attempt / n for n in receipt['evidence_files'])}
            self.assertEqual(set(final_attempt.iterdir()) - expected,
                             {final_attempt / 'unlisted-late-raw-evidence.txt'})
        observations.append({'case': mode,
            'point': 'after final kernel-only Audit.recheck returns, before immutable_guard and completed_closure.recheck',
            'passed_result_published': True, 'persistent_mismatch': changed,
            'proof_acceptance': False, 'full_port_complete': False})

    def test_final_kernel_log_mutation_is_currently_accepted(self): self.kernel_failure('kernel_log')
    def test_final_kernel_extra_raw_file_is_currently_accepted(self): self.kernel_failure('kernel_extra_file')

started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process/lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real runner forbidden')))
    with (E / 'diagnostic-tests.log').open('x') as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(FinalKernel))
assert all(sha(C / name) == digest for name, digest in pins.items())
report = {'schema': 'certified_main_independent_final_kernel_evidence_diagnostic_v2',
    'status': 'blocking_counterexamples_reproduced' if result.wasSuccessful() else 'diagnostic_failed',
    'tests': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
    'elapsed_seconds': time.monotonic() - started, 'observations': observations,
    'source_sha256': pins, 'script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'diagnostic-tests.log'),
    'actual_main_evidence_read': False, 'actual_certificate_issued': False,
    'actual_consumer_authorization_created': False, 'compiler_or_kernel_executed': False,
    'proof_lock_acquired': False, 'temporary_fake_fixtures_only': True,
    'proof_acceptance': False, 'full_port_complete': False}
with (E / 'diagnostic.json').open('x') as stream:
    json.dump(report, stream, indent=2); stream.write('\n')
print(json.dumps({key: report[key] for key in ('status', 'tests', 'elapsed_seconds', 'failures', 'errors', 'observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
