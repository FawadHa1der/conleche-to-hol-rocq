#!/usr/bin/env python3
"""Independent fake-only source-review attacks. Never run proof tools."""
import io
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
CLOUD = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CLOUD))
import test_review_rocq_extension as fixtures

review = fixtures.review

class IndependentReviewAttacks(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='synthetic-independent-extension-review-')
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        for target in ('linux_job.run', 'subprocess.Popen', 'fcntl.flock'):
            blocker = patch(target, side_effect=AssertionError('real proof/process/lock forbidden'))
            blocker.start()
            self.addCleanup(blocker.stop)

    def test_rejects_launch_flag_unknown_to_frozen_argparse(self):
        c = fixtures.Case(self.base)
        c.mutate_json(c.launch_path, lambda r: r['command_argv'].__setitem__(
            r['command_argv'].index('--source-pins'), '--source_pins'))
        c.launch_sha = fixtures.sha(c.launch_path)
        with self.assertRaises(RuntimeError):
            c.audit()

    def test_rechecks_original_current_source_alias_after_origin_pass(self):
        c = fixtures.Case(self.base)
        source = self.base / 'FixtureC.v'
        retained = self.base / 'original-current-source.v'
        changed = self.base / 'changed-current-source.v'
        source.rename(retained)
        changed.write_text('(* mutated current source during synthetic audit *)\n')
        source.symlink_to(retained)
        original = review.full.verify_origin
        original_unlink, original_symlink = os.unlink, os.symlink
        count = 0
        def change_after_second_pass(*args):
            nonlocal count
            count += 1
            result = original(*args)
            if count == 2:
                original_unlink(source)
                original_symlink(changed, source)
            return result
        with patch.object(review.full, 'verify_origin', side_effect=change_after_second_pass):
            with self.assertRaises(RuntimeError):
                c.audit()

    def test_rechecks_external_plan_alias_after_origin_pass(self):
        c = fixtures.Case(self.base)
        retained = self.base / 'retained-plan.json'
        changed = self.base / 'changed-plan.json'
        c.plan_path.rename(retained)
        changed.write_text('{"changed_during_synthetic_audit":true}\n')
        c.plan_path.symlink_to(retained)
        # Producers hash canonical paths in receipt maps. Preserve that same
        # selected path by using the original plan as the retained target and
        # a request/launch alias that initially resolves to it.
        alias = self.base / 'plan-alias.json'
        c.plan_path.unlink()
        retained.rename(c.plan_path)
        alias.symlink_to(c.plan_path)
        c.mutate_json(c.request_path, lambda r: r.update(plan=str(alias)))
        c.anchors[2] = fixtures.sha(c.request_path)
        c.mutate_json(c.launch_path, lambda r: r['command_argv'].__setitem__(
            r['command_argv'].index('--plan') + 1, str(alias)))
        c.launch_sha = fixtures.sha(c.launch_path)
        original = review.full.verify_origin
        original_unlink, original_symlink = os.unlink, os.symlink
        count = 0
        def change_after_second_pass(*args):
            nonlocal count
            count += 1
            result = original(*args)
            if count == 2:
                original_unlink(alias)
                original_symlink(changed, alias)
            return result
        with patch.object(review.full, 'verify_origin', side_effect=change_after_second_pass):
            with self.assertRaises(RuntimeError):
                c.audit()

    def test_rechecks_marker_directory_alias_after_origin_pass(self):
        c = fixtures.Case(self.base)
        directory = c.build / 'compiled'
        retained = self.base / 'retained-compiled'
        changed = self.base / 'changed-compiled'
        directory.rename(retained)
        shutil.copytree(retained, changed)
        c.mutate_json(changed / 'FixtureC.json', lambda r: r.update(source_sha256='0' * 64))
        directory.symlink_to(retained, target_is_directory=True)
        original = review.full.verify_origin
        original_unlink, original_symlink = os.unlink, os.symlink
        count = 0
        def change_after_second_pass(*args):
            nonlocal count
            count += 1
            result = original(*args)
            if count == 2:
                original_unlink(directory)
                original_symlink(changed, directory, target_is_directory=True)
            return result
        with patch.object(review.full, 'verify_origin', side_effect=change_after_second_pass):
            with self.assertRaises(RuntimeError):
                c.audit()

if __name__ == '__main__':
    unittest.main(verbosity=2)
