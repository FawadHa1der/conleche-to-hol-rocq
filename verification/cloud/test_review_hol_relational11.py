#!/usr/bin/env python3
"""Pure fail-closed boundary/resource checks; no proof or compiler execution."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review_hol_relational11 as review


class RelationalReviewTests(unittest.TestCase):
    def setUp(self):
        self.paths = [Path('/fixture') / value for value in ('core', 'prefix', 'foundation', 'checker', 'base32', 'base64')]
        self.result = {
            'status': 'fresh_relational11_exact22_exports_and_state_extension_passed',
            'baseline_project_units_replayed_if_passed': 129,
            'fresh_mathematical_compiler_opens': ['Hol_loader', 'Hol_fast'],
            'core_build': str(self.paths[0]), 'prefix': str(self.paths[1]), 'foundation_build': str(self.paths[2]),
            'checker5_build': str(self.paths[3]), 'base32_build': str(self.paths[4]), 'base64_build': str(self.paths[5]),
            'base64_result_sha256': review.relational.BASE64_RESULT_SHA,
            'base64_ledger_sha256': review.relational.BASE64_LEDGER_SHA,
            'expected_export_ledger_sha256': review.relational.LEDGER_SHA,
            'scope': '11 selected relational mathematical units after exact prefix118; not registry446 or stage2',
            'full_port_complete': False, 'port_proof_acceptance': False, 'historical_registry_identity_claimed': False,
            'historical_mathematical_compile_argv_recovered': False}
        self.receipt = {'policy': {'timeout_seconds': 480, 'rss_cap_bytes': 1024 ** 3,
                        'reserve_bytes': 7 * 1024 ** 3, 'sampling_seconds': 0.1},
                        'sampled_peak_group_rss_bytes': 240 * 1024 ** 2, 'minimum_headroom_bytes': 12 * 1024 ** 3}

    def test_exact_boundaries_and_policy_pass(self):
        review.check_boundary(self.result, *self.paths)
        review.check_policy(self.receipt, 480)

    def test_every_boundary_field_required(self):
        for key in self.result:
            with self.subTest(key=key):
                result = copy.deepcopy(self.result)
                del result[key]
                with self.assertRaises(ValueError):
                    review.check_boundary(result, *self.paths)

    def test_false_flags_are_literal_and_exceptions_rejected(self):
        for key in ('full_port_complete', 'port_proof_acceptance', 'historical_registry_identity_claimed',
                    'historical_mathematical_compile_argv_recovered'):
            for value in (True, 0, None, 'false'):
                with self.subTest(key=key, value=value):
                    result = {**self.result, key: value}
                    with self.assertRaises(ValueError):
                        review.check_boundary(result, *self.paths)
        with self.assertRaises(ValueError):
            review.check_boundary({**self.result, 'exception': 'past failure'}, *self.paths)

    def test_forged_status_paths_identity_and_namespace_rejected(self):
        for key, value in (('status', 'command_passed_not_proof_accepted'), ('base64_build', '/other'),
                           ('base64_result_sha256', '0' * 64), ('base64_ledger_sha256', '0' * 64),
                           ('baseline_project_units_replayed_if_passed', 446),
                           ('fresh_mathematical_compiler_opens', ['Hol_loader', 'Hol_fast', 'Con_leche'])):
            with self.assertRaises(ValueError):
                review.check_boundary({**self.result, key: value}, *self.paths)

    def test_resource_policy_weakening_or_mismatch_rejected(self):
        for key, value in (('timeout_seconds', 481), ('rss_cap_bytes', 2 * 1024 ** 3),
                           ('reserve_bytes', 6 * 1024 ** 3), ('sampling_seconds', 1.0)):
            receipt = copy.deepcopy(self.receipt)
            receipt['policy'][key] = value
            with self.assertRaises(ValueError):
                review.check_policy(receipt, 480)
        for key, value in (('sampled_peak_group_rss_bytes', 1024 ** 3 + 1),
                           ('minimum_headroom_bytes', 7 * 1024 ** 3 - 1)):
            with self.assertRaises(ValueError):
                review.check_policy({**self.receipt, key: value}, 480)


if __name__ == '__main__':
    unittest.main()
