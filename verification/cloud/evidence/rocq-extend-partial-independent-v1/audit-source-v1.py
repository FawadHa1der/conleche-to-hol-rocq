#!/usr/bin/env python3
"""Independent frozen partial-origin extension review; fake-only proof fixtures."""
from pathlib import Path
import datetime
import io
import json
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).parent
OUT = HERE / 'review-v1.json'
LOG = HERE / 'synthetic-tests-v1.log'
assert not OUT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rocq_extend_partial as candidate
import test_rocq_extend_partial as original
from test_rocq_extend import GOOD_SUMMARY, put, sha

PINS = {
    'rocq_extend_partial.py': 'e6541f8400fbc802174bf218d5688f5d716f15af77382bb4d17d1d0c0372559d',
    'test_rocq_extend_partial.py': 'c32a43d794452d308d6345e5d56173d99f2e9f6d01f21090df32d761cc7c95d9',
    'ROCQ_PARTIAL_EXTENSION.md': '08ec10a4f32d0aff00d5e6d073e39e5c31eccd2dbccf778aa75c7cf4947eead2',
    **candidate.PINNED, **candidate.ext.FROZEN,
}
for name, expected in PINS.items():
    assert sha(CLOUD / name) == expected, name


class IndependentTests(unittest.TestCase):
    setUp = original.PartialExtensionTests.setUp
    verify_origin = original.PartialExtensionTests.verify_origin
    run_extension = original.PartialExtensionTests.run_extension

    def rewrite(self, path, value):
        path.chmod(0o644)
        put(path, value)

    def rehash_receipt(self, path, mutate=None, log=None):
        row = candidate.ext.read(path)
        if mutate:
            mutate(row)
        if log is not None:
            path.with_name('command.log').write_text(log)
        request = candidate.ext.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        put(path, row)

    def reject_post_kernel(self, mutation):
        receipt = self.fixture.receipt
        def fake_receipt(command, cwd, inputs, outputs, log):
            created = receipt(command, cwd, inputs, outputs, log)
            if cwd != self.partial_build and Path(command[0]).name == 'coqchk':
                mutation(cwd, created[0])
            return created
        with patch.object(self.fixture, 'receipt', side_effect=fake_receipt):
            result, _, _ = self.run_extension(expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_adapter_keeps_complete_ultimate_and_partial_metadata(self):
        origin = self.verify_origin()
        partial_result = candidate.ext.read(self.certificate)
        marker = candidate.ext.read(self.fixture.origin / 'compiled/FixtureA.json')
        required = [self.fixture.origin / 'compiled/FixtureA.json', Path(marker['receipt']),
                    self.certificate, self.partial_build / 'preflight.json', self.partial_build / 'origin-info.json',
                    self.partial_build / 'source-plan.json', self.partial_build / 'origin-index.json',
                    self.partial_build / 'copy-manifest.json', self.partial_build / 'copies/FixtureA.json',
                    Path(partial_result['kernel_receipt']['receipt'])]
        for receipt_path in (Path(marker['receipt']), Path(partial_result['kernel_receipt']['receipt'])):
            row = candidate.ext.read(receipt_path)
            required.extend(receipt_path.with_name(name) for name in row['evidence_files'])
        for path in required:
            self.assertEqual(origin['metadata'][str(path)], sha(path))
        for build in (self.fixture.origin, self.partial_build):
            for suffix in ('.v', '.vo'):
                path = build / ('FixtureA' + suffix)
                self.assertEqual(origin['artifacts'][str(path)], sha(path))
        self.assertNotIn('FixtureB', origin['modules'])

    def test_internally_rehashed_wrong_ultimate_compile_marker_is_refused(self):
        def mutation(build, attempt):
            path = build / 'copies/FixtureA.json'
            row = candidate.ext.read(path)
            row['original_compile_marker']['sha256'] = '0' * 64
            self.rewrite(path, row)
            markerpath = build / 'compiled/FixtureA.json'
            marker = candidate.ext.read(markerpath)
            marker['copy_receipt_sha256'] = sha(path)
            self.rewrite(markerpath, marker)
        self.reject_post_kernel(mutation)

    def test_internally_rehashed_compiler_receipt_missing_prerequisite_is_refused(self):
        def mutation(build, attempt):
            markerpath = build / 'compiled/FixtureB.json'
            marker = candidate.ext.read(markerpath)
            path = Path(marker['receipt'])
            def omit_dependency(row):
                del row['inputs'][str(build / 'FixtureA.vo')]
            self.rehash_receipt(path, omit_dependency)
            marker['receipt_sha256'] = sha(path)
            self.rewrite(markerpath, marker)
        self.reject_post_kernel(mutation)

    def test_internally_rehashed_final_kernel_without_reused_object_is_refused(self):
        def mutation(build, attempt):
            def omit_object(row):
                del row['inputs'][str(build / 'FixtureA.vo')]
            self.rehash_receipt(attempt / 'receipt.json', omit_object)
        self.reject_post_kernel(mutation)

    def test_internally_rehashed_unsafe_partial_origin_is_refused(self):
        result = candidate.ext.read(self.certificate)
        path = Path(result['kernel_receipt']['receipt'])
        self.rehash_receipt(path, log=GOOD_SUMMARY.replace('Axioms: <none>', 'Axioms: SyntheticUnsafe'))
        result['kernel_receipt']['receipt_sha256'] = sha(path)
        self.rewrite(self.certificate, result)
        with self.assertRaisesRegex(RuntimeError, 'assumption category'):
            candidate.verify_origin(self.certificate, sha(self.certificate), self.fixture.prefix)

    def test_complete_source_pins_required_before_any_new_job(self):
        old_put = original.put
        def seed(path, value):
            if path.name == 'next-pins.json':
                value = {n: digest for n, digest in value.items() if n != 'FixtureB'}
            old_put(path, value)
        with patch.object(original, 'put', side_effect=seed):
            result, calls, _ = self.run_extension(expected_failure=True)
        self.assertEqual(result['status'], 'not_passed')
        self.assertEqual(calls, [])
        self.assertFalse((self.build / 'FixtureA.vo').exists())


suite = unittest.TestSuite([
    unittest.defaultTestLoader.loadTestsFromTestCase(original.PartialExtensionTests),
    unittest.defaultTestLoader.loadTestsFromTestCase(IndependentTests),
])
stream = io.StringIO()
with patch.object(candidate.linux_job, 'run', side_effect=AssertionError('Real proof runner forbidden')), \
     patch.object(candidate.linux_job.subprocess, 'Popen', side_effect=AssertionError('Child process forbidden')), \
     patch.object(candidate.linux_job.fcntl, 'flock', side_effect=AssertionError('Shared proof lock forbidden')):
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
LOG.write_text(stream.getvalue())
for name, expected in PINS.items():
    assert sha(CLOUD / name) == expected, name
actual_prior_review = CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json'
assert sha(actual_prior_review) == '83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332'
report = {
    'status': 'source_review_cleared' if outcome.wasSuccessful() else 'source_review_failed',
    'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'candidate_and_frozen_sha256': PINS, 'review_script_sha256': sha(__file__), 'test_log_sha256': sha(LOG),
    'tests_run': outcome.testsRun, 'candidate_tests': 19, 'independent_tests': outcome.testsRun - 19,
    'failures': len(outcome.failures), 'errors': len(outcome.errors),
    'actual_partial583_independent_review': str(actual_prior_review),
    'actual_partial583_independent_review_sha256': sha(actual_prior_review),
    'ultimate_compiler_partial_copy_kernel_and_new_prerequisite_lineage_checked': True,
    'complete_new_target_closure_kernel_audit_required_even_for_all_reuse': True,
    'uncertified_old_objects_must_compile': True,
    'real_runner_forbidden_by_mock': True, 'proof_lock_forbidden_by_mock': True, 'child_processes_forbidden_by_mock': True,
    'actual_extension_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
    'scope': 'Frozen source review and temporary fake-only test clearance; separate actual partial583 result independently audited earlier; no corrected879 execution or acceptance claim',
}
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
if not outcome.wasSuccessful():
    print(stream.getvalue())
    raise SystemExit(1)
