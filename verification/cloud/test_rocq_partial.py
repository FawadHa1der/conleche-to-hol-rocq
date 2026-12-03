#!/usr/bin/env python3
"""Synthetic partial certification tests; real runner/process/lock forbidden."""
import copy
import fcntl
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import rocq_partial as partial
from test_rocq_extend import Fixture, GOOD_SUMMARY, put, sha

class PartialTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-rocq-partial-')
        self.addCleanup(self.tmp.cleanup)
        self.fixture = Fixture(Path(self.tmp.name))
        # The original B compile is intentionally not available for reuse and
        # no old kernel result is required. Only A is a verified closed prefix.
        (self.fixture.origin / 'compiled/FixtureB.json').unlink()
        self.fixture.resultpath.unlink()
        self.build = self.fixture.base / 'partial'
        for target in ('rocq_partial.linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('real process/runner/lock forbidden in synthetic test'))
            blocker.start()
            self.addCleanup(blocker.stop)

    def info(self):
        return partial.verify_compiled_prefix(self.fixture.origin, self.fixture.identitysha, self.fixture.prefix)

    def prepare(self):
        return partial.prepare(self.fixture.origin, self.fixture.identitysha, self.fixture.prefix, self.build, 1)

    def verify_prepared(self):
        return partial.verify_prepared(self.build, sha(self.build / 'preflight.json'), self.fixture.prefix)

    def simulate_kernel(self, mode='pass'):
        def run(command, cwd, evidence, inputs, outputs, *limits):
            self.assertEqual(Path(command[0]).name, 'coqchk')
            self.assertEqual(command[-1], 'ConLeche.FixtureA')
            self.assertEqual(outputs, [])
            log = GOOD_SUMMARY
            if mode == 'unsafe':
                log = log.replace('Axioms: <none>', 'Axioms: SyntheticUnsafe')
            if mode == 'object':
                (self.build / 'FixtureA.vo').chmod(0o644)
                (self.build / 'FixtureA.vo').write_text('changed synthetic copied object')
            if mode == 'origin':
                (self.fixture.origin / 'FixtureA.vo').write_text('changed original object')
            attempt, _ = self.fixture.receipt(command, cwd, inputs, outputs, log)
            r = partial.ext.read(attempt / 'receipt.json')
            if mode == 'failure':
                r['status'], r['exit_code'], r['failure'] = 'command_failed', 2, 'synthetic kernel failure'
                put(attempt / 'receipt.json', r)
            return attempt, r
        return patch.object(partial.linux_job, 'run', side_effect=run)

    def execute(self, mode='pass'):
        with self.simulate_kernel(mode), patch.dict(os.environ, {'PATH': os.environ.get('PATH', '')}, clear=True):
            return partial.execute(self.build, sha(self.build / 'preflight.json'), self.fixture.prefix)

    def test_verified_closed_prefix_does_not_require_old_kernel(self):
        info = self.info()
        self.assertEqual(info['subset_plan']['order'], ['FixtureA'])
        self.assertEqual(info['subset_plan']['targets'], ['FixtureA'])
        self.assertEqual(len(info['original_plan']['modules']), 2)

    def test_frontier_covers_branching_closed_subset(self):
        plan = copy.deepcopy(self.fixture.plan)
        plan['order'].append('FixtureC')
        plan['modules']['FixtureC'] = {'path': 'fixture.v', 'sha256': '0' * 64, 'imports': ['FixtureA']}
        plan['targets'] = ['FixtureB', 'FixtureC']
        subset = partial.subset_plan(plan, {'FixtureA', 'FixtureB', 'FixtureC'})
        self.assertEqual(subset['targets'], ['FixtureB', 'FixtureC'])

    def test_nonclosed_prefix_is_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'dependency-closed'):
            partial.subset_plan(self.fixture.plan, {'FixtureB'})

    def test_unknown_or_empty_completed_set_is_rejected(self):
        for names in (set(), {'Unknown'}):
            with self.assertRaises(RuntimeError): partial.subset_plan(self.fixture.plan, names)

    def test_identity_anchor_is_mandatory(self):
        for value in (None, '', 'bad'):
            with self.assertRaises(RuntimeError):
                partial.verify_compiled_prefix(self.fixture.origin, value, self.fixture.prefix)

    def test_self_consistent_changed_identity_inventory_is_rejected(self):
        (self.fixture.prefix / 'lib/new-library').write_text('synthetic addition')
        self.fixture.identity['library_sha256'] = partial.ext.fresh.libraries(self.fixture.prefix)
        put(self.fixture.origin / 'identity.json', self.fixture.identity)
        with self.assertRaises(RuntimeError): self.info()

    def test_missing_retained_prerequisite_marker_rejected(self):
        # Restore B's successful marker from its still-preserved fixture
        # compile receipt, then remove A: the retained set is not closed.
        candidate = next(p for p in (self.fixture.origin / 'evidence').glob('*/receipt.json')
                         if partial.ext.read(p)['command'][-1:] == ['FixtureB.v'])
        put(self.fixture.origin / 'compiled/FixtureB.json', {'source_sha256': sha(self.fixture.origin / 'FixtureB.v'),
            'object_sha256': sha(self.fixture.origin / 'FixtureB.vo'), **partial.ext.receipt_ref(candidate)})
        (self.fixture.origin / 'compiled/FixtureA.json').unlink()
        with self.assertRaisesRegex(RuntimeError, 'dependency-closed'): self.info()

    def test_original_full_dependency_adjacency_required(self):
        (self.fixture.origin / 'dependency-adjacency-abcd.json').unlink()
        with self.assertRaisesRegex(RuntimeError, 'adjacency missing'): self.info()

    def test_uncompiled_staged_source_change_rejected(self):
        (self.fixture.origin / 'FixtureB.v').write_text('changed old staged failed source')
        with self.assertRaises(RuntimeError): self.info()

    def test_current_repository_source_not_read_as_old_staged_source(self):
        # A changed working source is distinct from the frozen staged source.
        elsewhere = self.fixture.base / 'working/FixtureB.v'
        elsewhere.parent.mkdir()
        elsewhere.write_bytes((self.fixture.origin / 'FixtureB.v').read_bytes())
        self.fixture.plan['modules']['FixtureB']['path'] = str(elsewhere)
        put(self.fixture.origin / 'source-plan.json', self.fixture.plan)
        self.fixture.identity['plan_sha256'] = sha(self.fixture.origin / 'source-plan.json')
        put(self.fixture.origin / 'identity.json', self.fixture.identity)
        self.fixture.identitysha = sha(self.fixture.origin / 'identity.json')
        elsewhere.write_text('new reviewed repair; old stage stays unchanged')
        self.assertEqual(self.info()['subset_plan']['targets'], ['FixtureA'])

    def test_prepare_writes_copies_and_no_kernel_result(self):
        preflight = self.prepare()
        self.assertEqual(preflight['status'], 'prepared_no_kernel_execution')
        self.assertFalse((self.build / 'partial-result.json').exists())
        self.assertEqual((self.build / 'FixtureA.vo').read_bytes(), (self.fixture.origin / 'FixtureA.vo').read_bytes())
        self.assertFalse((self.build / 'FixtureB.vo').exists())
        self.verify_prepared()

    def test_expected_count_is_checked_before_destination_creation(self):
        with self.assertRaisesRegex(RuntimeError, 'count differs'):
            partial.prepare(self.fixture.origin, self.fixture.identitysha, self.fixture.prefix, self.build, 2)
        self.assertFalse(self.build.exists())

    def test_preparation_refuses_existing_destination(self):
        self.build.mkdir()
        with self.assertRaises(FileExistsError): self.prepare()

    def test_copied_object_mutation_refused(self):
        self.prepare()
        (self.build / 'FixtureA.vo').chmod(0o644)
        (self.build / 'FixtureA.vo').write_text('changed copy')
        with self.assertRaises(RuntimeError): self.verify_prepared()

    def test_copied_lineage_mutation_refused(self):
        self.prepare()
        path = self.build / 'copies/FixtureA.json'
        path.chmod(0o644)
        row = partial.ext.read(path)
        row['prerequisites'] = {'Unverified': {}}
        put(path, row)
        with self.assertRaises(RuntimeError): self.verify_prepared()

    def test_snapshot_raw_evidence_mutation_refused(self):
        self.prepare()
        index = partial.ext.read(self.build / 'origin-index.json')
        row = next(v for p, v in index.items() if p.endswith('command.log'))
        path = Path(row['snapshot'])
        path.chmod(0o644)
        path.write_text('changed raw evidence snapshot')
        with self.assertRaises(RuntimeError): self.verify_prepared()

    def test_mocked_certificate_passes_strict_gate_and_keeps_scope_false(self):
        self.prepare()
        result = self.execute()
        path = self.build / 'partial-result.json'
        checked, _, info = partial.verify_certificate(path, sha(path), self.fixture.prefix)
        self.assertEqual(result, checked)
        self.assertEqual(result['status'], 'partial_recursive_kernel_certification_passed')
        self.assertEqual((result['source_modules'], result['original_plan_modules']), (1, 2))
        self.assertFalse(result['proof_acceptance'])
        self.assertFalse(result['full_port_complete'])
        self.assertEqual(set(info['modules']), {'FixtureA'})

    def test_failed_kernel_never_gets_a_passed_certificate(self):
        self.prepare()
        with self.assertRaisesRegex(RuntimeError, 'command failed'): self.execute('failure')
        result = partial.ext.read(self.build / 'partial-result.json')
        self.assertEqual(result['status'], 'not_passed')

    def test_unsafe_kernel_summary_never_gets_a_passed_certificate(self):
        self.prepare()
        with self.assertRaisesRegex(RuntimeError, 'assumption category'): self.execute('unsafe')
        self.assertEqual(partial.ext.read(self.build / 'partial-result.json')['status'], 'not_passed')

    def test_post_kernel_copy_and_origin_mutation_refused(self):
        for mode in ('object', 'origin'):
            with self.subTest(mode=mode):
                # Use an isolated prepared generation for each negative case.
                self.prepare()
                with self.assertRaises(RuntimeError): self.execute(mode)
                self.assertEqual(partial.ext.read(self.build / 'partial-result.json')['status'], 'not_passed')
                if mode == 'object':
                    self.build = self.fixture.base / 'partial-second'

    def test_no_resume_after_actual_attempt(self):
        self.prepare()
        self.execute()
        with self.assertRaisesRegex(RuntimeError, 'not resumable'): self.execute()

    def test_interrupted_attempt_without_terminal_result_is_not_resumed(self):
        self.prepare()
        (self.build / 'evidence').mkdir()
        with self.assertRaisesRegex(RuntimeError, 'not resumable'): self.execute()

    def test_rehashed_certificate_cannot_claim_uncompiled_target(self):
        self.prepare()
        self.execute()
        path = self.build / 'partial-result.json'
        row = partial.ext.read(path)
        row['targets'] = ['FixtureB']
        path.chmod(0o644)
        put(path, row)
        with self.assertRaisesRegex(RuntimeError, 'scope or provenance'):
            partial.verify_certificate(path, sha(path), self.fixture.prefix)

    def test_certificate_requires_pinned_result_and_real_success_boundary(self):
        self.prepare()
        path = self.build / 'partial-result.json'
        with self.assertRaises(FileNotFoundError): partial.verify_certificate(path, '0' * 64, self.fixture.prefix)
        self.execute()
        with self.assertRaises(RuntimeError): partial.verify_certificate(path, '0' * 64, self.fixture.prefix)
        for value in ('', None):
            with self.assertRaises(RuntimeError): partial.verify_certificate(path, value, self.fixture.prefix)

if __name__ == '__main__':
    unittest.main(verbosity=2)
