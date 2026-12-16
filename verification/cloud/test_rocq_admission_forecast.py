"""Check the read-only staging forecast against both recorded admissions."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import rocq_admission_forecast as pre
import rocq_incremental as inc


class Forecast(unittest.TestCase):
    def test_observations(self):
        self.assertEqual(pre.observed_costs(), {
            'agua-effects-audit-v1': 4399505408, 'agua-effects-audit-v2': 5047160832,
        })

    def test_both_preflight_decisions_are_advisory(self):
        for name, admitted in zip(pre.OBSERVATIONS, (False, True), strict=True):
            sample = json.loads((pre.EVIDENCE / name / 'preflight.json').read_bytes())['memory']
            result = pre.forecast('agua-effects', sample)
            self.assertGreaterEqual(sample['effective_headroom_bytes'], result['kernel_admission_bytes'])
            self.assertEqual(result['estimated_margin_bytes'] >= 0, admitted)
            for key in ('admission_decided', 'proof_job_run', 'recursive_kernel_checked',
                        'proof_acceptance', 'full_port_complete'):
                self.assertIs(result[key], False)

    def test_keeps_the_original_threshold(self):
        for profile in inc.joint_profiles():
            policy = inc.policies(profile)
            gate = policy['reserve_bytes'] + policy['rss_cap_bytes']
            for offset in (-1, 0, 1):
                sample = {'effective_headroom_bytes': gate + 5047160832 + offset}
                result = pre.forecast(profile, sample)
                self.assertEqual(result['kernel_admission_bytes'], gate)
                self.assertEqual(result['estimated_shortfall_bytes'], max(0, -offset))
                self.assertEqual(result['estimated_margin_bytes'], offset)
                self.assertEqual(inc.policies(profile), policy)

    def test_never_assumes_cache_reclaim(self):
        with mock.patch.object(pre, 'observed_costs', return_value={'one': -1, 'two': -20}):
            result = pre.forecast('agua-effects', {'effective_headroom_bytes': 0})
            self.assertEqual(result['estimated_staging_bytes'], 0)
            self.assertEqual(result['estimated_shortfall_bytes'], result['kernel_admission_bytes'])

    def test_no_fallback_on_unexpected_input(self):
        for value in (True, -1, 0.5, '4'):
            with self.assertRaises(ValueError):
                pre.forecast('agua-effects', {'effective_headroom_bytes': value})
        with self.assertRaises(ValueError):
            pre.forecast('agua', {'effective_headroom_bytes': 0})

    def test_mutating_an_observation_invalidates_it(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base = root / 'rocq-admission-forecast-v1'
            base.mkdir()
            for name in pre.OBSERVATIONS:
                (root / name).mkdir()
                for p in ((root / name / 'preflight.json'), base / (name + '.json')):
                    p.write_bytes((pre.EVIDENCE / p.relative_to(root)).read_bytes())
            self.assertEqual(pre.observed_costs(root), pre.observed_costs())
            for p in root.glob('*/*.json'):
                old = p.read_bytes()
                p.write_bytes(old + b' ')
                with self.assertRaisesRegex(ValueError, 'changed admission evidence'):
                    pre.observed_costs(root)
                p.write_bytes(old)


if __name__ == '__main__':
    unittest.main()
