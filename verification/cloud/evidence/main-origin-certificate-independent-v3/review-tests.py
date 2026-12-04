#!/usr/bin/env python3
"""Narrow independent v3 format/path review; synthetic fixtures only."""
import sys
sys.dont_write_bytecode = True
import ast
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
            raise AssertionError('actual Main evidence forbidden')
sys.addaudithook(native_guard)
import test_rocq_main_origin_certificate_v3 as tests
import rocq_main_origin_certificate_v3 as candidate
def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
manifest_path = C / 'evidence/main-origin-certificate-source-v3/source-freeze.json'
assert sha(manifest_path) == '90e3955bb4c46402cd6e4e3ada8c941305e93ada2c63fcf0dcf00384d5c05fa2'
manifest = json.loads(manifest_path.read_text())
pins = {name: row['sha256'] for name, row in manifest['files'].items()}
pins.update(manifest['preserved_sources'])
pins.update(json.loads((C / 'evidence/main-origin-certificate-source-v2/source-preparation.json').read_text())['preserved_v1_and_helper_pins'])
assert all(sha(C / name) == digest for name, digest in pins.items())

class Independent(unittest.TestCase):
    def test_exact_minimal_text_and_normalized_all_function_equivalence(self):
        before = (C / 'rocq_main_origin_certificate_v2.py').read_text()
        after = (C / 'rocq_main_origin_certificate_v3.py').read_text()
        replacements = [('Version 2 one-generation', 'Version 3 one-generation'),
            ("SCHEMA = 'rocq_main_origin_certificate_v2'", "SCHEMA = 'rocq_main_origin_certificate_v3'"),
            ("REQUEST_SCHEMA = 'rocq_main_origin_certificate_request_v2'", "REQUEST_SCHEMA = 'rocq_main_origin_certificate_request_v3'"),
            ("CONSUMER_SOURCE = CLOUD / 'rocq_extend_main_certified_v1.py'", "CONSUMER_SOURCE = CLOUD / 'rocq_extend_main_certified_v2.py'"),
            ("'schema': 'verified_main_origin_certificate_v2'", "'schema': 'verified_main_origin_certificate_v3'")]
        expected = before
        for old, new in replacements:
            self.assertEqual(expected.count(old), 1)
            expected = expected.replace(old, new)
        self.assertEqual(after, expected)
        normalize = after.replace("'verified_main_origin_certificate_v3'", "'verified_main_origin_certificate_v2'")
        funcs = lambda s: {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(s).body if isinstance(n, ast.FunctionDef)}
        self.assertEqual(len(funcs(before)), 19)
        self.assertEqual(funcs(before), funcs(normalize))

    def test_production_concrete_consumer_gate_refuses_before_origin_traversal(self):
        with tempfile.TemporaryDirectory(prefix='independent-v3-issuer-') as tmp:
            c = tests.CertificateCase(Path(tmp))
            with patch.object(candidate.main_audit, 'verify_completed_main_extension',
                              side_effect=AssertionError('must fail before origin traversal')):
                with self.assertRaises(RuntimeError):
                    candidate.issue(c.request_path, c.request_sha, c.destination)
            self.assertFalse(c.destination.exists())

    def test_validator_api_anchor_required_before_any_certificate_path_read(self):
        for value in (None, '', 'A' * 64, 'a' * 63, True):
            with self.subTest(value=value), patch.object(candidate, 'exclusive_file_identity',
                    side_effect=AssertionError('must fail before leaf read')):
                with self.assertRaises(RuntimeError):
                    candidate.verify_certificate(Path('/tmp/nonexistent-fake-certificate'), value)

selected = [
    'test_issue_then_strict_readonly_validation_and_no_resume',
    'test_persistent_mutation_after_complete_validation_never_returns_new_anchor',
    'test_terminal_certificate_external_hardlink_rejected',
    'test_v2_request_schema_cannot_enter_v3_issuer',
    'test_v3_verified_tag_and_rejection_of_v2_certificate_schema',
    'test_old_consumer_filename_rejected_even_with_coherent_fake_review']
suite = unittest.TestSuite(tests.CertificateTests(name) for name in selected)
suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(Independent))
started = time.monotonic()
with contextlib.ExitStack() as guards:
    for obj, name in ((subprocess, 'Popen'), (subprocess, 'run'), (fcntl, 'flock')):
        guards.enter_context(patch.object(obj, name, side_effect=AssertionError('real process/lock forbidden')))
    guards.enter_context(patch('linux_job.run', side_effect=AssertionError('real proof runner forbidden')))
    with (E / 'tests.log').open('x') as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
assert all(sha(C / name) == digest for name, digest in pins.items())
report = {'schema': 'main_origin_certificate_independent_synthetic_tests_v3',
    'status': 'passed' if result.wasSuccessful() else 'failed', 'tests': result.testsRun,
    'selected_supplied_tests': selected, 'additional_independent_tests': 3,
    'elapsed_seconds': time.monotonic() - started, 'failures': len(result.failures), 'errors': len(result.errors),
    'source_sha256': pins, 'script_sha256': sha(__file__), 'test_log_sha256': sha(E / 'tests.log'),
    'actual_main_evidence_read': False, 'actual_certificate_issued': False,
    'actual_consumer_authorization_created': False, 'compiler_or_kernel_executed': False,
    'proof_lock_acquired': False, 'temporary_fake_fixtures_only': True,
    'proof_acceptance': False, 'full_port_complete': False}
with (E / 'test-results.json').open('x') as stream:
    json.dump(report, stream, indent=2); stream.write('\n')
print(json.dumps({key: report[key] for key in ('status', 'tests', 'elapsed_seconds', 'failures', 'errors')}))
raise SystemExit(0 if result.wasSuccessful() else 1)
