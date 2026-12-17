"""Compare the serial replay, diagnostic exit and all command policies."""
import inspect
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_hol_knot_replay as historical
import hol_knot_lfp as lfp
import hol_parallel_hashes as current
import linux_job
import replay_hol_knot as original


class Supervisor(unittest.TestCase):
    def test_receipt_hash_and_execution(self):
        self.assertEqual(current.sha(original.__file__),
                         '96bfc7c73558b54f12b7c3d1a7df8a322728259e4311b3bf50c8eb5670f82a42')
        self.assertEqual(current.sha(historical.__file__),
                         '826a2a003bc79b0d38786435f2ea8f88cfc01ddde5e514cf597ffaefa189e733')
        self.assertIs(original.run, linux_job.run)
        self.assertIs(current.run, current.supervisor.run)
        self.assertIs(lfp.check, historical)
        self.assertIs(lfp.current, current)
        self.assertNotEqual(current.RUNNER_SHA, historical.RUNNER_SHA)
        self.assertEqual(current.sha(linux_job.__file__), historical.RUNNER_SHA)
        self.assertEqual(current.sha(current.supervisor.__file__), current.RUNNER_SHA)
        self.assertEqual(inspect.getsource(original.execute).replace(
            'entry, s2.RUNNER_SHA, cache', 'entry, RUNNER_SHA, cache'),
            inspect.getsource(current.execute))
        for f in (current.check_commands, current.reconstruct):
            self.assertEqual(inspect.getsource(f), inspect.getsource(getattr(historical, f.__name__)))

    def test_both_digests_bound_and_wrong_runner_fails(self):
        controls = current.supervisor_files()
        for mod in (linux_job, current.supervisor, current):
            key = Path(mod.__file__)
            self.assertEqual(controls[key], current.sha(key))
            if mod is not linux_job:
                self.assertEqual(lfp.CHECKERS[key], controls[key])
        with patch.object(current, 'RUNNER_SHA', historical.RUNNER_SHA):
            with self.assertRaisesRegex(ValueError, 'different hashing supervisor'):
                current.supervisor_files()

    def test_original_failure_preserved_without_launch(self):
        with tempfile.TemporaryDirectory() as td, patch.object(current, 'run') as launch:
            build = Path(td).resolve() / 'trial'
            plan = dict(first=356,last=356)
            prepared = plan, [{}], {}, {}, {}, set(), [], [], [], Path(td), None
            with patch.object(current.s2, 'check_search', side_effect=ValueError('stop before launch')):
                with self.assertRaisesRegex(ValueError, 'stop before launch'):
                    current.execute(build, prepared, None, {})
            launch.assert_not_called()
            report = json.loads((build/'knot-result.json').read_bytes())
            self.assertIn('ValueError: stop before launch', report['exception'])
            self.assertEqual(report['status'], 'incomplete')
            self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
            self.assertEqual(report['commands'], [])


if __name__ == '__main__':
    unittest.main()
