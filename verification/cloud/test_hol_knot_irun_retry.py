"""Exercise the retry recipe and dual source checks without executing HOL."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import hol_knot_irun_retry as runner
import hol_irun_retry_exit as monitor


class Retry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ctrl = runner.controls()
        prior = runner.previous
        with patch.object(prior, 'selection', wraps=prior.selection) as capture:
            # Use the original selector with the same catalogue prefix as preview.
            cls.preview = runner.static_preview(715)
            cls.plan, cls.files, *_ = prior.selection(*capture.call_args.args)
        cls.original = cls.files[runner.tactics.FILE]
        cls.staged = runner.tactics.repair(cls.original)
        cls.other = cls.plan['ordered_sources'][1]['unit'].lower() + '.ml'

    def test_controls_and_plan(self):
        self.assertEqual(len(self.ctrl), 4)
        self.assertEqual(runner.CLOUD / Path(monitor.DRIVER).name, Path(runner.__file__).resolve())
        self.assertEqual(self.preview['plan_sha256'], runner.previous.PLAN715)
        self.assertEqual(self.preview['sources'], 148)
        self.assertEqual(self.preview['exports'], 453)
        self.assertEqual(len(self.preview['tactic_changes']), 3)
        self.assertFalse(self.preview['full_port_complete'])
        self.assertFalse(self.preview['proof_acceptance'])

    def test_only_one_stage_change(self):
        files, inputs = self.files.copy(), {}
        fixture = (self.plan, [], files, inputs, {}, set(), [], [], [], None, None)
        with patch.object(runner.previous, 'prepare', return_value=fixture):
            runner.prepare(Path('test'), 715, [], 'fixture')
        self.assertEqual(inputs, self.ctrl)
        self.assertEqual(files, {**self.files, runner.tactics.FILE: self.staged})
        self.assertEqual(hashlib.sha256(self.staged).hexdigest(), runner.tactics.STAGED)
        with self.assertRaises(ValueError):
            runner.tactics.repair(self.staged)
        with self.assertRaises(ValueError):
            runner.tactics.repair(self.original + b' ')

    def test_complete_staged_bindings(self):
        with TemporaryDirectory() as directory:
            build = Path(directory)
            for key, data in self.files.items():
                (build / key).write_bytes(data)
            changed = build / runner.tactics.FILE
            other = build / self.other
            with self.assertRaisesRegex(ValueError, 'wrong staged proof'):
                runner.staged_bindings(build, self.plan)
            changed.write_bytes(self.staged)
            runner.staged_bindings(build, self.plan)
            other.write_bytes(self.files[self.other] + b' ')
            with self.assertRaisesRegex(ValueError, 'wrong staged proof'):
                runner.staged_bindings(build, self.plan)
            other.unlink()
            other.symlink_to(runner.ORIGINALS / self.other)
            with self.assertRaisesRegex(ValueError, 'linked staged source'):
                runner.staged_bindings(build, self.plan)


if __name__ == '__main__':
    unittest.main()
