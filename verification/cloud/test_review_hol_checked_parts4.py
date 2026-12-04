#!/usr/bin/env python3
"""Pure fail-closed boundary/resource checks; no proof or compiler execution."""
import copy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_hol_checked_parts4 as review


class CheckedParts4ReviewTests(unittest.TestCase):
    def setUp(self):
        self.paths = [Path('/fixture') / value for value in ('core', 'prefix', 'foundation', 'checker', 'base32', 'base64', 'relational11', 'table21', 'checked_parts56')]
        self.scopes = {'Fixture': ['Hol_loader', 'Hol_fast']}
        self.result = {
            'status': 'fresh_checked_parts4_exact9_exports_and_state_extension_passed',
            'baseline_project_units_replayed_if_passed': 210,
            'fresh_mathematical_compiler_opens': self.scopes,
            'core_build': str(self.paths[0]), 'prefix': str(self.paths[1]), 'foundation_build': str(self.paths[2]),
            'checker5_build': str(self.paths[3]), 'base32_build': str(self.paths[4]), 'base64_build': str(self.paths[5]), 'relational11_build': str(self.paths[6]), 'table21_build': str(self.paths[7]), 'checked_parts56_build': str(self.paths[8]),
            'checked_parts56_result_sha256': review.four.CHECKED_PARTS56_RESULT_SHA,
            'checked_parts56_ledger_sha256': review.four.CHECKED_PARTS56_LEDGER_SHA,
            'checked_parts56_actual_review_sha256': review.four.PREDECESSOR_ACTUAL_REVIEW_SHA,
            'checked_parts56_runtime_receipt_sha256': review.four.PREDECESSOR_RUNTIME_RECEIPT_SHA,
            'expected_export_ledger_sha256': review.four.LEDGER_SHA,
            'scope': '4 selected checked-parts mathematical units after exact prefix206; not registry446 or stage2',
            'full_port_complete': False, 'port_proof_acceptance': False, 'historical_registry_identity_claimed': False,
            'historical_mathematical_compile_argv_recovered': False, 'historical_ordered_compiler_opens_recovered': True}
        self.receipt = {'policy': {'timeout_seconds': 720, 'rss_cap_bytes': 1024 ** 3,
                        'reserve_bytes': 7 * 1024 ** 3, 'sampling_seconds': 0.1},
                        'sampled_peak_group_rss_bytes': 240 * 1024 ** 2, 'minimum_headroom_bytes': 12 * 1024 ** 3}

    def test_exact_boundaries_and_policy_pass(self):
        review.check_boundary(self.result, *self.paths, self.scopes)
        review.check_policy(self.receipt, 720)

    def test_missing_actual_result_refused_after_driver_identity_checks(self):
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory)] * 10
            with patch.object(review.linux_job, 'sha', side_effect=[review.DRIVER_SHA, review.PREDECESSOR_REVIEW_SHA]) as hashes, \
                 patch.object(review.linux_job, 'run', side_effect=AssertionError('proof execution forbidden')) as run:
                with self.assertRaises(FileNotFoundError):
                    review.verify_checked_parts4_result(*paths)
                self.assertEqual(hashes.call_count, 2)
                run.assert_not_called()

    def test_every_boundary_field_required(self):
        for key in self.result:
            with self.subTest(key=key):
                result = copy.deepcopy(self.result)
                del result[key]
                with self.assertRaises(ValueError):
                    review.check_boundary(result, *self.paths, self.scopes)

    def test_false_flags_are_literal_and_exceptions_rejected(self):
        for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                    'historical_mathematical_compile_argv_recovered'):
            for value in (True, 0, None, 'false'):
                with self.subTest(key=key, value=value):
                    result = {**self.result, key: value}
                    with self.assertRaises(ValueError):
                        review.check_boundary(result, *self.paths, self.scopes)
        with self.assertRaises(ValueError):
            review.check_boundary({**self.result, 'exception': 'past failure'}, *self.paths, self.scopes)

    def test_forged_status_paths_identity_and_namespace_rejected(self):
        for key, value in (('status', 'command_passed_not_proof_accepted'), ('base64_build', '/other'),
                           ('checked_parts56_result_sha256', '0' * 64), ('checked_parts56_ledger_sha256', '0' * 64),
                           ('checked_parts56_actual_review_sha256', '0' * 64),
                           ('checked_parts56_runtime_receipt_sha256', '0' * 64),
                           ('baseline_project_units_replayed_if_passed', 446),
                           ('fresh_mathematical_compiler_opens', {'Fixture': ['Hol_fast', 'Hol_loader']})):
            with self.assertRaises(ValueError):
                review.check_boundary({**self.result, key: value}, *self.paths, self.scopes)

    def test_recovered_ordered_opens_claim_requires_literal_true(self):
        for value in (False, 1, None, "true"):
            with self.assertRaisesRegex(ValueError, "compiler-open boundary"):
                review.check_boundary({**self.result, 'historical_ordered_compiler_opens_recovered': value},
                                      *self.paths, self.scopes)

    def test_resource_policy_weakening_or_mismatch_rejected(self):
        for key, value in (('timeout_seconds', 721), ('rss_cap_bytes', 2 * 1024 ** 3),
                           ('reserve_bytes', 6 * 1024 ** 3), ('sampling_seconds', 1.0)):
            receipt = copy.deepcopy(self.receipt)
            receipt['policy'][key] = value
            with self.assertRaises(ValueError):
                review.check_policy(receipt, 720)
        for key, value in (('sampled_peak_group_rss_bytes', 1024 ** 3 + 1),
                           ('minimum_headroom_bytes', 7 * 1024 ** 3 - 1)):
            with self.assertRaises(ValueError):
                review.check_policy({**self.receipt, key: value}, 720)


if __name__ == '__main__':
    unittest.main()
