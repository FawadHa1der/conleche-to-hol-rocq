#!/usr/bin/env python3
"""Synthetic acceptance-guard tests; no real proof tools are executed."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from linux_job import GIB, run, sha
from rocq_fresh import (CATEGORIES, checked_receipt, dependency_adjacency,
                        kernel_summary, source_provenance, validate_order, run_with_dependency_identity)


class HelperIdentityTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.helper = Path(self.tmp.name) / 'dependency-helper.py'
        self.helper.write_text('PUSH = ["OriginalTarget"]\n')
        self.expected = sha(self.helper)

    def tearDown(self):
        self.tmp.cleanup()

    def test_unchanged_helper_runs(self):
        with patch('rocq_fresh.run', return_value='synthetic-result') as runner:
            self.assertEqual(run_with_dependency_identity(self.expected, helper_path=self.helper), 'synthetic-result')
            runner.assert_called_once_with()

    def test_changed_helper_refuses_before_launch(self):
        self.helper.write_text('PUSH = ["ChangedTarget"]\n')
        with patch('rocq_fresh.run') as runner:
            with self.assertRaisesRegex(RuntimeError, 'dependency helper changed'):
                run_with_dependency_identity(self.expected, helper_path=self.helper)
            runner.assert_not_called()

    def test_changed_helper_during_execution_refuses_result(self):
        def mutate():
            self.helper.write_text('PUSH = ["ChangedTarget"]\n')
            return 'success-shaped-result'
        with patch('rocq_fresh.run', side_effect=mutate):
            with self.assertRaisesRegex(RuntimeError, 'dependency helper changed'):
                run_with_dependency_identity(self.expected, helper_path=self.helper)


class SummaryTests(unittest.TestCase):
    def setUp(self):
        self.good = 'CONTEXT SUMMARY\n===============\n' + '\n'.join('* ' + c + ' <none>' for c in CATEGORIES)

    def test_empty_categories(self):
        self.assertEqual(set(kernel_summary(self.good).values()), {'empty'})

    def test_missing_summary(self):
        with self.assertRaises(RuntimeError):
            kernel_summary(self.good.replace('CONTEXT SUMMARY', ''))

    def test_duplicate_summary(self):
        with self.assertRaises(RuntimeError):
            kernel_summary(self.good + '\nCONTEXT SUMMARY')

    def test_nonempty(self):
        with self.assertRaises(RuntimeError):
            kernel_summary(self.good.replace('Axioms: <none>', 'Axioms: Bad.axiom'))

    def test_duplicate_mixed_category(self):
        with self.assertRaises(RuntimeError):
            kernel_summary(self.good + '\n* Axioms: Bad.axiom')


class DependenciesTests(unittest.TestCase):
    def setUp(self):
        self.entries = {'A': {'imports': []}, 'B': {'imports': ['A']}}
        self.build = Path('/workspace/synthetic-proof-build')
        self.prefix = Path('/workspace/synthetic-proof-prefix')

    def test_order(self):
        validate_order(['A', 'B'], self.entries, ['A', 'B'])

    def test_missing_node(self):
        with self.assertRaises(RuntimeError):
            validate_order(['A'], self.entries, ['A', 'B'])

    def test_duplicate(self):
        with self.assertRaises(RuntimeError):
            validate_order(['A', 'B', 'B'], self.entries, ['A', 'B'])

    def test_reverse(self):
        with self.assertRaises(RuntimeError):
            validate_order(['B', 'A'], self.entries, ['A', 'B'])

    def test_authoritative_adjacency(self):
        actual = dependency_adjacency('A.vo A.vos: A.v\nB.vo B.vos: B.v A.vo\n', self.entries, self.build, self.prefix)
        self.assertEqual(actual, {'A': [], 'B': ['A']})

    def test_missing_dependency(self):
        with self.assertRaises(RuntimeError):
            dependency_adjacency('A.vo: A.v\nB.vo: B.v\n', self.entries, self.build, self.prefix)

    def test_unplanned_dependency(self):
        with self.assertRaises(RuntimeError):
            dependency_adjacency('A.vo: A.v\nB.vo: B.v C.vo\n', self.entries, self.build, self.prefix)

    def test_source_pin_change(self):
        with self.assertRaises(RuntimeError):
            source_provenance({'X64Words': {'sha256': 'bad'}})


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.source = self.root / 'source.v'
        self.source.write_text('synthetic input; not a proof')
        self.output = self.root / 'output'
        self.command = [sys.executable, '-c', 'from pathlib import Path; Path("output").write_text("synthetic")']
        self.attempt, self.receipt = run(self.command, self.root, self.root / 'evidence', [self.source], [self.output],
                                         5, GIB, 2 * GIB, self.root / 'lock')
        self.saved = {'receipt': str(self.attempt / 'receipt.json'), 'receipt_sha256': sha(self.attempt / 'receipt.json')}

    def tearDown(self):
        self.tmp.cleanup()

    def check(self, **changes):
        args = dict(saved=self.saved, command=self.command, cwd=self.root,
                    inputs=[self.source], outputs=[self.output], executable_hash=sha(sys.executable))
        args.update(changes)
        return checked_receipt(**args)

    def test_valid_link(self):
        self.assertEqual(self.check(), self.attempt)

    def test_unrelated_success_command(self):
        with self.assertRaises(RuntimeError):
            self.check(command=[sys.executable, '-c', 'pass'])

    def test_altered_input(self):
        self.source.write_text('changed')
        with self.assertRaises(RuntimeError):
            self.check()

    def test_altered_output(self):
        self.output.write_text('changed')
        with self.assertRaises(RuntimeError):
            self.check()

    def test_altered_log(self):
        log = self.attempt / 'command.log'
        log.chmod(0o644)
        log.write_text('forged')
        with self.assertRaises(RuntimeError):
            self.check()

    def test_failure_field_rejected(self):
        path = self.attempt / 'receipt.json'
        path.chmod(0o644)
        self.receipt['failure'] = 'failure despite success-shaped status'
        path.write_text(json.dumps(self.receipt))
        self.saved['receipt_sha256'] = sha(path)
        with self.assertRaises(RuntimeError):
            self.check()


if __name__ == '__main__':
    unittest.main(verbosity=2)
