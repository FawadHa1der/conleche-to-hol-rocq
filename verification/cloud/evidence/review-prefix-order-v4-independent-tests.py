#!/usr/bin/env python3
"""Independent V4 result/replay probes, synthetic data only, no actual proof jobs."""
import sys
sys.dont_write_bytecode = True
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

CLOUD = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
PINS = {
    'rocq_failed_main_prefix_common_v4.py': 'e29444b642f49d15ecfc71e6d59ec28da6a77dad09b7bffb362c5f870d8d0b71',
    'rocq_failed_main_prefix_v4.py': '376c8d0a735f6815c970611c8229c7d079b71dad87c886d8de5cd5815c4275c6',
    'review_rocq_failed_main_prefix_v4.py': '0cca100b6a3024c0d3a690ed29bef17153d831fa39f036208052cf578186cea2',
}
for name, digest in PINS.items():
    assert hashlib.sha256((CLOUD / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(CLOUD))
from failed_main_prefix_test_support_v4 import fake_only
from test_rocq_failed_main_prefix_v4 import Case, C

class IndependentOrderReview(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='independent-fake-prefix-order-v4-')
        self.addCleanup(self.temp.cleanup)
        self.guard = fake_only()
        self.guard.__enter__()
        self.addCleanup(self.guard.__exit__, None, None, None)
        self.case = Case(Path(self.temp.name))

    def test_bad_sort_retains_null_order_and_stops_before_adjacency(self):
        self.case.log_override['coqdep_sort'] = 'FixtureA.v'
        result = self.case.run()
        self.assertEqual(result['status'], 'not_passed')
        self.assertIsNone(result['coqdep_sort_order'])
        self.assertEqual([row[0] for row in self.case.calls], ['coqdep_sort'])

    def test_adjacency_failure_retains_actual_order_without_kernel(self):
        self.case.log_override['coqdep_adjacency'] = 'FixtureA.vo: FixtureA.v\nFixtureB.vo: FixtureB.v\n'
        result = self.case.run()
        self.assertEqual(result['status'], 'not_passed')
        self.assertEqual(result['coqdep_sort_order'], ['FixtureA', 'FixtureB'])
        self.assertEqual([row[0] for row in self.case.calls], ['coqdep_sort', 'coqdep_adjacency'])
        self.assertNotIn('recursive_kernel_checked', result)

    def test_producer_rejects_replay_order_disagreement(self):
        original = C.verify_commands
        def changed(*args, **kwargs):
            report = original(*args, **kwargs)
            report['coqdep_sort_order'] = list(reversed(report['coqdep_sort_order']))
            return report
        with patch.object(C, 'verify_commands', side_effect=changed):
            result = self.case.run()
        self.assertEqual(result['status'], 'not_passed')
        self.assertIn('actual new sort replay differs', result['exception'])
        self.assertEqual(result['coqdep_sort_order'], ['FixtureA', 'FixtureB'])
        self.assertNotIn('recursive_kernel_checked', result)

    def test_completed_auditor_rejects_second_pass_order_disagreement(self):
        result = self.case.run()
        self.assertEqual(result['status'], 'new_closed_prefix_recursive_kernel_passed', result.get('exception'))
        original = C.verify_commands
        replay_calls = []
        def changed(*args, **kwargs):
            report = original(*args, **kwargs)
            replay_calls.append(copy.deepcopy(report))
            if len(replay_calls) == 2:
                report['coqdep_sort_order'] = list(reversed(report['coqdep_sort_order']))
            return report
        with patch.object(C, 'verify_commands', side_effect=changed):
            with self.assertRaisesRegex(RuntimeError, 'terminal whole kernel summary differs'):
                self.case.audit()
        self.assertEqual(len(replay_calls), 2)
        self.assertEqual(replay_calls[0], replay_calls[1])
        self.assertEqual(self.case.audit()['coqdep_sort_order'], result['coqdep_sort_order'])

if __name__ == '__main__':
    unittest.main(verbosity=2)
