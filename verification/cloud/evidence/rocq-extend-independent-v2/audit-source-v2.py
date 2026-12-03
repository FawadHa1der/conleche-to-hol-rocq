#!/usr/bin/env python3
"""Independent fake-only review. Does not execute or accept proof artifacts."""
from pathlib import Path
import copy
import datetime
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
HERE = Path(__file__).parent
REPORT = HERE / 'review-v2.json'
LOG = HERE / 'synthetic-tests-v2.log'
assert not REPORT.exists() and not LOG.exists()
sys.path.insert(0, str(CLOUD))
import rocq_extend as extension
import test_rocq_extend as original

PINS = {
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'test_rocq_extend.py': '4493513cc80cd9bce2a13eb1b9f9085e86cdc8c3415b2fbd05ab271b279b1a6c',
    'ROCQ_EXTENSION_DESIGN.md': '787ada4d1a2d415d6ad240ae3c96603bf0fa425c2526a081773350f5f560db13',
    **extension.FROZEN,
}
for name, expected in PINS.items():
    assert extension.digest(CLOUD / name) == expected, name


class IndependentTests(unittest.TestCase):
    setUp = original.OriginTests.setUp
    tearDown = original.OriginTests.tearDown
    run_mocked_extension = original.OriginTests.run_mocked_extension

    def test_anchor_api_rejects_every_invalid_format_before_reading(self):
        for value in (None, '', 0, {}, [], 'A' * 64, 'a' * 63, 'a' * 65, 'g' * 64):
            for side in (0, 1):
                hashes = [self.fixture.resultsha, self.fixture.identitysha]
                hashes[side] = value
                with self.subTest(value=value, side=side), self.assertRaisesRegex(RuntimeError, 'complete lowercase digest'):
                    extension.verify_origin(Path('/absent/synthetic-result.json'), hashes[0],
                                            Path('/absent/synthetic-prefix'), hashes[1])

    def test_unsupported_origin_driver_refused_even_with_new_identity_anchor(self):
        self.fixture.identity['driver_sha256'] = '0' * 64
        original.put(self.fixture.origin / 'identity.json', self.fixture.identity)
        self.fixture.identitysha = original.sha(self.fixture.origin / 'identity.json')
        with self.assertRaisesRegex(RuntimeError, 'unsupported origin'):
            self.fixture.verify()

    def test_extension_generation_is_not_an_origin(self):
        path = self.fixture.origin / 'extension-result.json'
        path.write_bytes(self.fixture.resultpath.read_bytes())
        with self.assertRaisesRegex(RuntimeError, 'explicit fresh-driver kernel result'):
            extension.verify_origin(path, original.sha(path), self.fixture.prefix, self.fixture.identitysha)

    def test_runtime_mismatch_refused_even_with_new_identity_anchor(self):
        self.fixture.identity['runtime']['ROCQLIB'] = '/synthetic-other-prefix/lib/coq'
        original.put(self.fixture.origin / 'identity.json', self.fixture.identity)
        self.fixture.identitysha = original.sha(self.fixture.origin / 'identity.json')
        with self.assertRaisesRegex(RuntimeError, 'unsupported origin'):
            self.fixture.verify()

    def test_rehashed_old_coqdep_missing_real_local_dependency_refused(self):
        record = self.fixture.origin / 'dependency-adjacency-abcd.json'
        link = extension.read(record)
        Path(link['receipt']).with_name('command.log').write_text('FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v\n')
        self.fixture.rehash_linked_receipt(record)
        with self.assertRaisesRegex(RuntimeError, 'authoritative dependency adjacency differs'):
            self.fixture.verify()

    def test_rehashed_kernel_without_complete_object_inputs_refused(self):
        def drop_object(row):
            del row['inputs'][str(self.fixture.origin / 'FixtureA.vo')]
        self.fixture.rehash_linked_receipt(self.fixture.resultpath, drop_object)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.fixture.verify()

    def test_each_nonempty_unsafe_assumption_category_refused_after_rehash(self):
        for index, category in enumerate(extension.fresh.CATEGORIES):
            with self.subTest(category=category):
                child = self.fixture.base / ('case-' + str(index))
                child.mkdir()
                fixture = original.Fixture(child)
                log = Path(fixture.result['receipt']).with_name('command.log')
                log.write_text(original.GOOD_SUMMARY.replace(category + ' <none>', category + ' SyntheticUnsafe'))
                fixture.rehash_linked_receipt(fixture.resultpath)
                with self.assertRaisesRegex(RuntimeError, 'assumption category'):
                    fixture.verify()

    def test_rehashed_true_origin_acceptance_claim_refused(self):
        def claim_acceptance(row):
            row['proof_acceptance'] = True
        self.fixture.rehash_linked_receipt(self.fixture.resultpath, claim_acceptance)
        with self.assertRaisesRegex(RuntimeError, 'linkage mismatch'):
            self.fixture.verify()

    def test_all_reused_objects_still_require_new_dependency_and_whole_kernel_checks(self):
        fixture = self.fixture
        planpath = fixture.base / 'all-reuse-plan.json'
        pinpath = fixture.base / 'all-reuse-pins.json'
        build = fixture.base / 'all-reuse-build'
        original.put(planpath, fixture.plan)
        original.put(pinpath, {n: row['sha256'] for n, row in fixture.plan['modules'].items()})
        calls = []
        def fake_run(command, cwd, evidence, inputs, outputs, *limits):
            calls.append(command)
            tool = Path(command[0]).name
            self.assertNotEqual(tool, 'coqc')
            if tool == 'coqdep':
                self.assertFalse(list(build.glob('*.vo')))
                log = ('FixtureA.v FixtureB.v\n' if '-sort' in command else
                       'FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v FixtureA.vo\n')
            else:
                self.assertEqual(tool, 'coqchk')
                self.assertEqual(command, [str(fixture.tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche', 'ConLeche.FixtureB'])
                self.assertTrue({str(build / (n + ext)) for n in fixture.plan['order'] for ext in ('.v', '.vo')} <= {str(p) for p in inputs})
                log = original.GOOD_SUMMARY
            attempt, _ = fixture.receipt(command, cwd, inputs, outputs, log)
            return attempt, extension.read(attempt / 'receipt.json')
        argv = ['rocq_extend.py', '--origin-kernel-result', str(fixture.resultpath),
                '--origin-kernel-result-sha256', fixture.resultsha, '--origin-identity-sha256', fixture.identitysha,
                '--plan', str(planpath), '--source-pins', str(pinpath), '--prefix', str(fixture.prefix),
                '--build', str(build), '--source-root', str(fixture.base)]
        with patch.object(sys, 'argv', argv), patch.object(extension.linux_job, 'run', side_effect=fake_run), patch.dict(os.environ, {}, clear=True), redirect_stdout(io.StringIO()):
            extension.main()
        result = extension.read(build / 'extension-result.json')
        self.assertEqual([Path(c[0]).name for c in calls], ['coqdep', 'coqdep', 'coqchk'])
        self.assertEqual((result['compiled_modules'], result['reused_modules']), (0, 2))
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_existing_destination_never_resumes_or_overwrites_origin(self):
        fixture = self.fixture
        argv = ['rocq_extend.py', '--origin-kernel-result', str(fixture.resultpath),
                '--origin-kernel-result-sha256', fixture.resultsha, '--origin-identity-sha256', fixture.identitysha,
                '--plan', str(fixture.origin / 'source-plan.json'), '--source-pins', str(fixture.pinpath),
                '--prefix', str(fixture.prefix), '--build', str(fixture.origin)]
        with patch.object(sys, 'argv', argv), self.assertRaises(FileExistsError):
            extension.main()
        self.assertEqual(original.sha(fixture.resultpath), fixture.resultsha)
        self.assertEqual(original.sha(fixture.origin / 'identity.json'), fixture.identitysha)
        self.assertFalse((fixture.origin / 'extension-result.json').exists())

    def test_mocked_extension_binds_identity_through_every_receipt_and_copy(self):
        checked = self.fixture.verify()
        build, _ = self.run_mocked_extension()
        for name in ('request.json', 'identity.json', 'origin-index.json', 'extension-result.json', 'copies/FixtureA.json'):
            self.assertEqual(extension.read(build / name)['origin_identity_sha256'], self.fixture.identitysha)
        index = extension.read(build / 'origin-index.json')
        self.assertEqual(set(index['metadata']), set(checked['metadata']))
        for source, row in index['metadata'].items():
            self.assertEqual(Path(source).read_bytes(), Path(row['snapshot']).read_bytes())
        for path in (build / 'evidence').glob('*/receipt.json'):
            row = extension.read(path)
            self.assertEqual(row['inputs'][str(self.fixture.origin / 'identity.json')], self.fixture.identitysha)
            self.assertFalse(row['proof_acceptance'])
            self.assertFalse(row['full_port_complete'])

    def rejected_kernel_mutation(self, mutate):
        receipt = self.fixture.receipt
        def wrap(command, cwd, inputs, outputs, log):
            result = receipt(command, cwd, inputs, outputs, log)
            if Path(command[0]).name == 'coqchk' and cwd != self.fixture.origin:
                mutate(cwd)
            return result
        with patch.object(self.fixture, 'receipt', side_effect=wrap), self.assertRaises(RuntimeError):
            self.run_mocked_extension()
        result = extension.read(self.fixture.base / 'new-build/extension-result.json')
        self.assertEqual(result['status'], 'not_passed')
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])

    def test_origin_identity_change_during_mocked_kernel_refused(self):
        def mutate(build):
            self.fixture.identity['library_sha256'] = {}
            original.put(self.fixture.origin / 'identity.json', self.fixture.identity)
        self.rejected_kernel_mutation(mutate)

    def test_self_consistent_copy_lineage_change_during_mocked_kernel_refused(self):
        def mutate(build):
            path = build / 'copies/FixtureA.json'
            record = extension.read(path)
            record['origin_identity_sha256'] = '0' * 64
            original.put(path, record)
            markerpath = build / 'compiled/FixtureA.json'
            marker = extension.read(markerpath)
            marker['copy_receipt_sha256'] = original.sha(path)
            original.put(markerpath, marker)
        self.rejected_kernel_mutation(mutate)

    def test_new_dependency_record_change_during_mocked_kernel_refused(self):
        def mutate(build):
            path = build / 'dependency-adjacency.json'
            record = extension.read(path)
            record['imports']['FixtureB'] = []
            original.put(path, record)
        self.rejected_kernel_mutation(mutate)

    def test_new_original_source_change_during_mocked_kernel_refused(self):
        def mutate(build):
            (self.fixture.base / 'new-sources/FixtureB.v').write_text('changed original source after staging')
        self.rejected_kernel_mutation(mutate)


suite = unittest.TestSuite([
    unittest.defaultTestLoader.loadTestsFromTestCase(original.OriginTests),
    unittest.defaultTestLoader.loadTestsFromTestCase(IndependentTests),
])
stream = io.StringIO()
# Even an accidental unmocked path cannot launch a job or touch the proof lock.
with patch.object(extension.linux_job, 'run', side_effect=AssertionError('Real proof runner forbidden in source review')), \
     patch.object(extension.linux_job.fcntl, 'flock', side_effect=AssertionError('Shared proof lock forbidden in source review')), \
     patch.object(extension.linux_job.subprocess, 'Popen', side_effect=AssertionError('Child process forbidden in source review')):
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
LOG.write_text(stream.getvalue())
for name, expected in PINS.items():
    assert extension.digest(CLOUD / name) == expected, name
report = {
    'status': 'source_review_cleared' if outcome.wasSuccessful() else 'source_review_failed',
    'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'candidate_and_frozen_sha256': PINS,
    'review_script_sha256': extension.digest(__file__),
    'test_log_sha256': extension.digest(LOG),
    'tests_run': outcome.testsRun,
    'candidate_tests': 29,
    'independent_tests': outcome.testsRun - 29,
    'failures': len(outcome.failures),
    'errors': len(outcome.errors),
    'scope': 'Independent source inspection and TemporaryDirectory fake-only tests; not real extension evidence',
    'v1_blocker': 'Origin kernel-result SHA did not bind identity.json and its complete toolchain inventory; v1 not approved',
    'v2_resolution': 'Mandatory separately reviewed identity SHA is validated before reads and bound through origin verification, controls, preserved evidence, copy lineage, and terminal result',
    'real_runner_forbidden_by_mock': True,
    'proof_lock_forbidden_by_mock': True,
    'child_processes_forbidden_by_mock': True,
    'actual_origin_independently_reverified': False,
    'actual_extension_executed': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}
REPORT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
if not outcome.wasSuccessful():
    print(stream.getvalue())
    raise SystemExit(1)
