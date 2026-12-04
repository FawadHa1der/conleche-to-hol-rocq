"""Pure completion-gate regressions: no live outputs, tools, processes or locks."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest import mock

PATH = Path(__file__).with_name('review_native_conleche.py')
spec = importlib.util.spec_from_file_location('native_review', PATH)
review = importlib.util.module_from_spec(spec)
spec.loader.exec_module(review)


class CompletedGateTests(unittest.TestCase):
    def good(self):
        return {'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                'finished_utc': '2026-12-04T00:00:00+00:00', 'proof_acceptance': False,
                'full_port_complete': False, 'runner_sha256': review.RUNNER_SHA}

    def test_complete_gate_accepts_only_execution_success(self):
        review.completed_receipt_gate(self.good())

    def test_incomplete_or_resource_stopped_gate_rejects(self):
        for status in ('running', 'started', 'resource_stopped', 'not_started', 'failed'):
            with self.subTest(status=status):
                row = self.good()
                row['status'] = status
                with self.assertRaises(ValueError):
                    review.completed_receipt_gate(row)

    def test_missing_timestamp_failure_or_overclaim_rejects(self):
        for key, value in [('finished_utc', ''), ('exit_code', 1), ('failure', 'reserve'),
                           ('proof_acceptance', True), ('full_port_complete', True), ('runner_sha256', 'changed')]:
            with self.subTest(key=key):
                row = self.good()
                row[key] = value
                with self.assertRaises(ValueError):
                    review.completed_receipt_gate(row)

    def test_incomplete_receipt_cannot_read_phase_or_load_worker(self):
        import json
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            row = self.good()
            row['status'] = 'running'
            path.write_text(json.dumps(row))
            with mock.patch.object(review, 'load_module', side_effect=AssertionError('worker must not load')):
                with self.assertRaisesRegex(ValueError, 'not completed'):
                    review.audit(path, review.sha(path))

    def test_wrong_receipt_anchor_rejects_before_json_reads(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/'receipt.json'
            path.write_text('{}')
            with mock.patch.object(review, 'read', side_effect=AssertionError('receipt must not parse')):
                with self.assertRaisesRegex(ValueError, 'digest differs'):
                    review.audit(path, '0'*64)

    def test_warning_classifier_keeps_unreviewed_warnings_pending(self):
        self.assertEqual(review.classify_warning({'level': 'warning', 'message': 'unused variable'}),
                         'warning_requires_human_scope_review')
        self.assertEqual(review.classify_warning({'level': 'warning', 'message': "declaration uses 'sorry'"}),
                         'admitted_declaration_requires_failure')
        self.assertEqual(review.classify_warning({'level': 'error', 'message': 'elaboration failed'}),
                         'error_requires_failure')


if __name__ == '__main__':
    unittest.main()
