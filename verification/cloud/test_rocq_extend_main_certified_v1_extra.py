#!/usr/bin/env python3
"""Additional isolated alias, late-verifier and schema regressions."""
import sys
sys.dont_write_bytecode = True
import copy
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_extend_main_certified_v1 as candidate
from test_rocq_extend_main_certified_v1 import ConsumerCase
from test_rocq_extend import sha


class ExtraTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-main-consumer-extra-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        for name in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            guard = patch(name, side_effect=AssertionError('real process/proof/lock forbidden'))
            guard.start(); self.addCleanup(guard.stop)

    def test_ancestor_alias_retarget_to_same_leaf_rejects(self):
        c = ConsumerCase(self.base)
        actual = self.base / 'actual-sources'; actual.mkdir()
        source = actual / 'FixtureD.v'; source.write_bytes(Path(c.plan['modules']['FixtureD']['path']).read_bytes())
        alias = self.base / 'source-alias'; alias.symlink_to(actual, target_is_directory=True)
        second = self.base / 'same-target-alias'; second.symlink_to(actual, target_is_directory=True)
        c.plan['modules']['FixtureD']['path'] = str(alias / 'FixtureD.v'); c.refresh()
        def changed(_):
            alias.unlink(); alias.symlink_to(second, target_is_directory=True)
            self.assertEqual((alias / 'FixtureD.v').resolve(), source)
        with patch.object(c, 'mutate_after_kernel', side_effect=changed), self.assertRaises(RuntimeError): c.run()

    def test_nested_prefix_alias_and_unlisted_descendant_rejects(self):
        c = ConsumerCase(self.base)
        def changed(_):
            extra = self.base / 'unlisted-toolchain'; extra.mkdir(); (extra / 'new-file').write_text('synthetic added library')
            (c.old.main.prefix / 'lib/nested-directory-alias').symlink_to(extra, target_is_directory=True)
        with patch.object(c, 'mutate_after_kernel', side_effect=changed), self.assertRaises(RuntimeError): c.run()

    def test_mutation_immediately_after_last_complete_issuer_verification_rejects(self):
        c = ConsumerCase(self.base); original = candidate.verify_origin; calls = 0
        def changed(*args):
            nonlocal calls
            value = original(*args); calls += 1
            if calls == 3:
                c.replace(c.certificate, c.certificate.read_text() + ' ')
            return value
        with patch.object(candidate, 'verify_origin', side_effect=changed), self.assertRaises(RuntimeError): c.run()
        self.assertEqual(calls, 3)
        self.assertEqual(candidate.ext.read(c.build / candidate.RESULT_NAME)['status'], 'not_passed')

    def test_self_consistent_wrong_receipt_policy_refused(self):
        c = ConsumerCase(self.base); original = c.old.main.fixture.set_policy
        def forged(attempt, policy):
            # Modify only the new consumer's receipt/request pair. All inherited
            # fake records remain exactly the already certified generation.
            if attempt.is_relative_to(c.build) and policy['timeout_seconds'] == 300:
                policy = candidate.profile.runner_policy(300, 4 * candidate.linux_job.GIB)
            original(attempt, policy)
        with patch.object(c.old.main.fixture, 'set_policy', side_effect=forged), self.assertRaises(RuntimeError): c.run()

    def test_duplicate_targets_order_and_disconnected_modules_refused(self):
        c = ConsumerCase(self.base); original = copy.deepcopy(c.plan)
        changes = [lambda p: p.update(targets=['FixtureD', 'FixtureD']),
                   lambda p: p.update(order=['FixtureA', 'FixtureB', 'FixtureB', 'FixtureD']),
                   lambda p: p.update(targets=['FixtureA']),
                   lambda p: p.update(order=['FixtureD', 'FixtureC', 'FixtureB', 'FixtureA'])]
        for change in changes:
            c.plan = copy.deepcopy(original); change(c.plan); c.refresh()
            with self.assertRaises(RuntimeError): c.run()
            self.assertFalse(c.build.exists()); self.assertFalse(c.calls)

    def test_missing_complete_origin_lineage_rejects_before_creation(self):
        c = ConsumerCase(self.base)
        (c.old.main.parent / 'copies/FixtureA.json').unlink()
        with self.assertRaises(FileNotFoundError): c.run()
        self.assertFalse(c.build.exists()); self.assertFalse(c.calls)

    def test_changed_pinned_helper_identity_fails_without_touching_frozen_file(self):
        original = candidate.sha
        altered = candidate.CLOUD / 'rocq_main_origin_certificate_v2.py'
        def fake_hash(path):
            return '0' * 64 if Path(path).resolve() == altered else original(path)
        with patch.object(candidate, 'sha', side_effect=fake_hash), self.assertRaisesRegex(RuntimeError, 'helper changed'):
            candidate.code_guard()

    def test_destination_alias_and_overlap_are_refused(self):
        c = ConsumerCase(self.base)
        real = self.base / 'real-destinations'; real.mkdir()
        alias = self.base / 'destination-alias'; alias.symlink_to(real, target_is_directory=True)
        for destination in (alias / 'next', c.certificate.parent / 'next', c.old.main.build / 'next'):
            c.args.build = destination
            with self.assertRaises(RuntimeError): c.run()
            self.assertFalse(destination.exists()); self.assertFalse(c.calls)


if __name__ == '__main__':
    unittest.main()
