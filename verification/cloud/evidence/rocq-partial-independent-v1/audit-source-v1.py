#!/usr/bin/env python3
"""Independent partial-certificate review using fake-only isolated fixtures."""
from pathlib import Path
import datetime
import io
import json
import os
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).parent
REPORT = HERE / 'review-v1.json'
LOG = HERE / 'synthetic-tests-v1.log'
assert not REPORT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rocq_partial as partial
import test_rocq_partial as original
from test_rocq_extend import GOOD_SUMMARY, put, sha

PINS = {
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'test_rocq_partial.py': 'a326e3f5d0647f1f220fcbb5ece15e302a77bca8520da0e350381b19bc44fa69',
    'ROCQ_PARTIAL_CERTIFICATION.md': '38a5768c82d9dd577288fb7d4aa6a5c9dd47e8ba173b26da6baae73fbc42ccdb',
    'rocq_extend.py': partial.EXTENSION_SHA,
    **partial.ext.FROZEN,
}
for name, expected in PINS.items():
    assert sha(CLOUD / name) == expected, name


class IndependentTests(unittest.TestCase):
    setUp = original.PartialTests.setUp
    info = original.PartialTests.info
    prepare = original.PartialTests.prepare
    verify_prepared = original.PartialTests.verify_prepared
    simulate_kernel = original.PartialTests.simulate_kernel
    execute = original.PartialTests.execute

    def rewrite(self, path, row):
        path.chmod(0o644)
        put(path, row)

    def restore_b_marker(self):
        path = next(p for p in (self.fixture.origin / 'evidence').glob('*/receipt.json')
                    if partial.ext.read(p)['command'][-1:] == ['FixtureB.v'])
        put(self.fixture.origin / 'compiled/FixtureB.json', {
            'source_sha256': sha(self.fixture.origin / 'FixtureB.v'),
            'object_sha256': sha(self.fixture.origin / 'FixtureB.vo'), **partial.ext.receipt_ref(path)})

    def certificate(self):
        path = self.build / 'partial-result.json'
        return partial.verify_certificate(path, sha(path), self.fixture.prefix)

    def rehash_certificate_receipt(self, mutate=None, log=None):
        resultpath = self.build / 'partial-result.json'
        result = partial.ext.read(resultpath)
        path = Path(result['kernel_receipt']['receipt'])
        row = partial.ext.read(path)
        if mutate:
            mutate(row)
        if log is not None:
            path.with_name('command.log').write_text(log)
        request = partial.ext.read(path.with_name('request.json'))
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
            request[key] = row[key]
        put(path.with_name('request.json'), request)
        row['evidence_files'] = {name: sha(path.with_name(name)) for name in row['evidence_files']}
        put(path, row)
        result['kernel_receipt']['receipt_sha256'] = sha(path)
        self.rewrite(resultpath, result)

    def test_bad_identity_anchor_rejected_before_origin_or_prefix_reads(self):
        for value in (None, '', 0, {}, [], 'A' * 64, 'a' * 63, 'g' * 64):
            with self.subTest(value=value), self.assertRaisesRegex(RuntimeError, 'explicit reviewed lowercase SHA256'):
                partial.verify_compiled_prefix(Path('/absent/origin'), value, Path('/absent/prefix'))

    def test_rehashed_full_old_coqdep_cannot_omit_uncompiled_target_dependency(self):
        path = self.fixture.origin / 'dependency-adjacency-abcd.json'
        row = partial.ext.read(path)
        Path(row['receipt']).with_name('command.log').write_text('FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v\n')
        self.fixture.rehash_linked_receipt(path)
        with self.assertRaisesRegex(RuntimeError, 'authoritative dependency adjacency differs'):
            self.info()

    def test_rehashed_retained_compiler_cannot_omit_actual_prerequisite(self):
        self.restore_b_marker()
        def mutate(row):
            del row['inputs'][str(self.fixture.origin / 'FixtureA.vo')]
        self.fixture.rehash_linked_receipt(self.fixture.origin / 'compiled/FixtureB.json', mutate)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.info()

    def test_semantically_bad_copy_lineage_rejected_even_with_rehashed_manifest_and_preflight(self):
        self.prepare()
        path = self.build / 'copies/FixtureA.json'
        row = partial.ext.read(path)
        row['original_identity_sha256'] = '0' * 64
        self.rewrite(path, row)
        manifestpath = self.build / 'copy-manifest.json'
        manifest = partial.ext.read(manifestpath)
        manifest['FixtureA'] = sha(path)
        self.rewrite(manifestpath, manifest)
        preflightpath = self.build / 'preflight.json'
        preflight = partial.ext.read(preflightpath)
        preflight['copy_manifest_sha256'] = sha(manifestpath)
        self.rewrite(preflightpath, preflight)
        with self.assertRaisesRegex(RuntimeError, 'lineage differs'):
            self.verify_prepared()

    def test_snapshot_cannot_point_at_original_even_with_rehashed_preflight(self):
        self.prepare()
        path = self.build / 'origin-index.json'
        index = partial.ext.read(path)
        source = next(iter(index))
        index[source]['snapshot'] = source
        self.rewrite(path, index)
        preflightpath = self.build / 'preflight.json'
        preflight = partial.ext.read(preflightpath)
        preflight['origin_index_sha256'] = sha(path)
        self.rewrite(preflightpath, preflight)
        with self.assertRaisesRegex(RuntimeError, 'snapshot mapping differs'):
            self.verify_prepared()

    def test_rehashed_kernel_receipt_must_include_every_subset_object(self):
        self.prepare()
        self.execute()
        def mutate(row):
            del row['inputs'][str(self.build / 'FixtureA.vo')]
        self.rehash_certificate_receipt(mutate)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.certificate()

    def test_rehashed_kernel_command_cannot_name_original_failed_target(self):
        self.prepare()
        self.execute()
        def mutate(row):
            row['command'][-1] = 'ConLeche.FixtureB'
        self.rehash_certificate_receipt(mutate)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.certificate()

    def test_each_unsafe_category_rejected_even_with_rehashed_certificate(self):
        for index, category in enumerate(partial.ext.fresh.CATEGORIES):
            with self.subTest(category=category):
                self.build = self.fixture.base / ('partial-category-' + str(index))
                self.prepare()
                self.execute()
                self.rehash_certificate_receipt(log=GOOD_SUMMARY.replace(category + ' <none>', category + ' SyntheticUnsafe'))
                with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                    self.certificate()

    def test_changed_completed_marker_set_invalidates_preflight(self):
        self.prepare()
        self.restore_b_marker()
        with self.assertRaisesRegex(RuntimeError, 'boundary changed'):
            self.verify_prepared()

    def test_actual_command_shape_limits_controls_and_distinct_certificate(self):
        self.prepare()
        def fake_run(command, cwd, evidence, inputs, outputs, *limits):
            info = self.info()
            self.assertEqual(command, partial.kernel_command(self.fixture.prefix, info['subset_plan']))
            self.assertEqual(inputs, partial.kernel_inputs(self.build, info))
            self.assertEqual(limits, (3600, 4 * partial.linux_job.GIB, 7 * partial.linux_job.GIB))
            self.assertEqual(outputs, [])
            for file in ('preflight.json', 'source-plan.json', 'copy-manifest.json', 'origin-index.json', 'origin-info.json', 'copies/FixtureA.json', 'FixtureA.v', 'FixtureA.vo'):
                self.assertIn(self.build / file, inputs)
            self.assertNotIn(self.build / 'FixtureB.vo', inputs)
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, GOOD_SUMMARY)
            return attempt, partial.ext.read(attempt / 'receipt.json')
        with patch.object(partial.linux_job, 'run', side_effect=fake_run), patch.dict(os.environ, {}, clear=True):
            result = partial.execute(self.build, sha(self.build / 'preflight.json'), self.fixture.prefix, 3600, 4, 7)
        self.assertEqual(result['schema'], 'rocq_partial_certificate_v1')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])
        self.assertFalse(list(self.build.glob('kernel-result-*.json')))
        self.assertFalse(self.fixture.resultpath.exists())
        self.certificate()
        path = self.build / 'partial-result.json'
        with self.assertRaisesRegex(RuntimeError, 'explicit fresh-driver kernel result'):
            partial.ext.verify_origin(path, sha(path), self.fixture.prefix, self.fixture.identitysha)


suite = unittest.TestSuite([
    unittest.defaultTestLoader.loadTestsFromTestCase(original.PartialTests),
    unittest.defaultTestLoader.loadTestsFromTestCase(IndependentTests),
])
stream = io.StringIO()
with patch.object(partial.linux_job, 'run', side_effect=AssertionError('Real runner forbidden')), \
     patch.object(partial.linux_job.fcntl, 'flock', side_effect=AssertionError('Shared proof lock forbidden')), \
     patch.object(partial.linux_job.subprocess, 'Popen', side_effect=AssertionError('Child process forbidden')):
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
LOG.write_text(stream.getvalue())
for name, expected in PINS.items():
    assert sha(CLOUD / name) == expected, name
report = {
    'status': 'source_review_cleared' if outcome.wasSuccessful() else 'source_review_failed',
    'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'candidate_and_frozen_sha256': PINS,
    'review_script_sha256': sha(__file__), 'test_log_sha256': sha(LOG),
    'tests_run': outcome.testsRun, 'candidate_tests': 24, 'independent_tests': outcome.testsRun - 24,
    'failures': len(outcome.failures), 'errors': len(outcome.errors),
    'scope': 'Independent complete source inspection and TemporaryDirectory fake-only tests; not actual preparation/kernel certification',
    'real_runner_forbidden_by_mock': True, 'proof_lock_forbidden_by_mock': True, 'child_processes_forbidden_by_mock': True,
    'actual_origin_independently_reverified': False, 'actual_preparation_executed': False, 'actual_kernel_executed': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
REPORT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
if not outcome.wasSuccessful():
    print(stream.getvalue())
    raise SystemExit(1)
