#!/usr/bin/env python3
"""Independent fake-only v2 certificate review; no actual Main evidence."""
import sys
sys.dont_write_bytecode = True
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

C = Path(__file__).resolve().parents[2]
E = Path(__file__).resolve().parent
sys.path.insert(0, str(C))

def deny_native(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        value = args[0].decode() if isinstance(args[0], bytes) else args[0]
        if Path(value).absolute().is_relative_to('/workspace/.proof-native'):
            raise AssertionError('actual Main/native evidence forbidden')

sys.addaudithook(deny_native)
import test_rocq_main_origin_certificate_v2 as tests
import rocq_main_origin_certificate_v2 as candidate

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

manifest_path = C / 'evidence/main-origin-certificate-source-v2/source-preparation.json'
assert sha(manifest_path) == '8e3bb79668479b3572948da7a3ccb014a0839370e22000646aec1a61f2de9f72'
manifest = json.loads(manifest_path.read_text())
pins = {name: row['sha256'] for name, row in manifest['files'].items()}
pins.update(manifest['preserved_v1_and_helper_pins'])
assert all(sha(C / name) == digest for name, digest in pins.items())
observations = []

class Independent(unittest.TestCase):
    def case(self):
        temporary = tempfile.TemporaryDirectory(prefix='independent-v2-main-origin-')
        self.addCleanup(temporary.cleanup)
        return tests.CertificateCase(Path(temporary.name))

    def test_default_concrete_consumer_gate_precedes_audit_and_destination_creation(self):
        c = self.case()
        with patch.object(candidate.main_audit, 'verify_completed_main_extension',
                          side_effect=AssertionError('must refuse before audit')):
            with self.assertRaises(RuntimeError):
                candidate.issue(c.request_path, c.request_sha, c.destination)
        self.assertFalse(c.destination.exists())

    def test_exact_v1_late_payload_mutation_counterexample_now_refuses(self):
        c = self.case(); original = candidate.verify_certificate; observed = {}
        def changed(path, expected):
            verified = original(path, expected)
            observed['verified'] = expected
            row = candidate.main_audit.full.read(path)
            row['reuse_scope'] = 'UNVERIFIED MUTATED CERTIFICATE'
            path.chmod(0o644); tests.put(path, row)
            observed['mutated'] = sha(path)
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=changed):
            with self.assertRaisesRegex(RuntimeError, 'changed after complete validation'):
                c.issue()
        self.assertNotEqual(observed['verified'], observed['mutated'])
        observations.append({'case': 'exact_v1_post_validation_payload_change', 'rejected': True})

    def test_exact_v1_external_terminal_hardlink_counterexample_now_refuses(self):
        c = self.case(); issued = c.issue(); path = Path(issued['certificate'])
        (c.base / 'outside-certificate-hardlink').hardlink_to(path)
        self.assertEqual(path.stat().st_nlink, 2)
        with self.assertRaisesRegex(RuntimeError, 'single-link regular file'):
            c.verify(issued['certificate_sha256'])
        observations.append({'case': 'exact_v1_external_terminal_hardlink', 'rejected': True})

    def test_issuer_refuses_different_hash_in_verifier_return_even_when_bytes_unchanged(self):
        c = self.case(); original = candidate.verify_certificate
        def altered_return(path, expected):
            verified = original(path, expected)
            verified['certificate_sha256'] = '0' * 64
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=altered_return):
            with self.assertRaisesRegex(RuntimeError, 'validated certificate return anchor'):
                c.issue()

    def test_issuer_refuses_same_bytes_with_late_changed_file_mode(self):
        c = self.case(); original = candidate.verify_certificate; observed = {}
        def changed_mode(path, expected):
            verified = original(path, expected)
            path.chmod(0o400)
            observed['same_hash'] = sha(path) == expected
            return verified
        with patch.object(candidate, 'verify_certificate', side_effect=changed_mode):
            with self.assertRaisesRegex(RuntimeError, 'identity after validation'):
                c.issue()
        self.assertTrue(observed['same_hash'])

    def late_snapshot(self, change, expected_error):
        c = self.case(); issued = c.issue(); terminal = Path(issued['certificate'])
        record = json.loads(terminal.read_text())
        snapshot = Path(next(iter(record['snapshots'].values()))['snapshot'])
        original = candidate.code_guard; calls = 0
        def late_change():
            nonlocal calls
            original(); calls += 1
            if calls == 4:
                change(c, snapshot)
        with patch.object(candidate, 'code_guard', side_effect=late_change), \
             patch.object(candidate, 'CONSUMER_SOURCE', c.consumer):
            with self.assertRaisesRegex(RuntimeError, expected_error):
                candidate.verify_certificate(terminal, issued['certificate_sha256'])
        self.assertEqual(calls, 4)

    def test_snapshot_link_added_after_full_inventory_is_rejected(self):
        self.late_snapshot(lambda c, p: (c.base / 'late-snapshot-link').hardlink_to(p),
                           'single-link regular file')

    def test_same_byte_snapshot_replacement_after_full_inventory_is_rejected(self):
        observed = {}
        def replace(c, path):
            before = sha(path); identity = path.stat().st_ino
            replacement = c.base / 'snapshot-replacement'
            replacement.write_bytes(path.read_bytes()); replacement.chmod(0o444)
            replacement.replace(path)
            observed['same_bytes_new_inode'] = sha(path) == before and path.stat().st_ino != identity
        self.late_snapshot(replace, 'final certificate/snapshot identity')
        self.assertTrue(observed['same_bytes_new_inode'])

    def test_terminal_symlink_to_identical_bytes_refused_before_origin_audit(self):
        c = self.case(); issued = c.issue(); path = Path(issued['certificate'])
        target = c.base / 'outside-identical-terminal'
        target.write_bytes(path.read_bytes()); path.unlink(); path.symlink_to(target)
        self.assertEqual(sha(path), issued['certificate_sha256'])
        with patch.object(candidate.main_audit, 'verify_completed_main_extension',
                          side_effect=AssertionError('leaf guard must precede origin traversal')):
            with self.assertRaisesRegex(RuntimeError, 'single-link regular file'):
                c.verify(issued['certificate_sha256'])

    def test_group_observation_raw_evidence_cannot_change_under_old_anchor(self):
        c = self.case(); c.raw['group_observation'].write_text('MUTATED SYNTHETIC OBSERVATION')
        with self.assertRaises(RuntimeError): c.verify_request()

    def test_nonprimitive_consumer_authorization_cannot_gain_kernel_bypass(self):
        c = self.case()
        c.mutate('consumer_review', lambda row: row.update(future_full_recursive_kernel_required=1))
        with self.assertRaises(RuntimeError): c.verify_request()

suite = unittest.defaultTestLoader.loadTestsFromName('test_rocq_main_origin_certificate_v2')
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process or lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real runner forbidden')))
    with (E / 'tests.log').open('x') as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
elapsed = time.monotonic() - started
assert all(sha(C / name) == digest for name, digest in pins.items())
report = {'schema': 'main_origin_certificate_independent_synthetic_tests_v2',
    'status': 'passed' if result.wasSuccessful() else 'failed', 'tests': result.testsRun,
    'supplied_tests': 29, 'additional_independent_tests': 10, 'elapsed_seconds': elapsed,
    'failures': len(result.failures), 'errors': len(result.errors), 'source_sha256': pins,
    'observations': observations, 'script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'tests.log'),
    'actual_main_evidence_read': False, 'actual_certificate_issued': False,
    'temporary_fake_certificate_fixtures_only': True, 'proof_process_or_lock': False,
    'proof_acceptance': False, 'full_port_complete': False}
with (E / 'test-results.json').open('x') as stream:
    json.dump(report, stream, indent=2); stream.write('\n')
print(json.dumps({key: report[key] for key in ('status', 'tests', 'elapsed_seconds', 'failures', 'errors', 'observations')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
