"""Static checks plus revalidation of the ten completed groups when available."""
import sys
import unittest
from copy import deepcopy

from reports import (BASE, EVIDENCE, HISTORY, WORKER, checked_report, overview,
                     read, report, review, roster, run)


class TestReports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bundles, cls.groups = roster()

    def test_source_roster(self):
        data = run()
        self.assertTrue(data['source_only'])
        self.assertEqual(data['group_sha256'],
                         '57839e4da96bac92fff0f7e4dd709eb3646007064e13f08174623d8b078ec3d8')

    def test_missing_repeated_or_misassigned(self):
        for replacement in ([], [self.groups[HISTORY][0]], self.groups[WORKER][:-1],
                            self.groups[WORKER][:-1]+[self.groups[HISTORY][0]]):
            with self.assertRaises(RuntimeError):
                overview(dict(self.groups, **{WORKER:replacement}))
        manifest = deepcopy(self.bundles['X64AlignedCapacityAssumptions']['queries'])
        manifest['X64CapNumericCall'][0] = self.groups[HISTORY][0]
        with self.assertRaises(RuntimeError):
            report(manifest)

    def test_previous_groups(self):
        if not RECHECK:
            self.skipTest('pass --previous for original compiler logs')
        count = 0
        for name, members in self.groups.items():
            if name in (WORKER, 'X64AlignedCapacityAssumptions'):
                continue
            build = 'x64-rom-check-a-prefix-v2' if name.startswith('X64') else 'agua-worker-rule-histories-v1'
            path = BASE / build
            origin, = read(EVIDENCE / build / 'check-origins.log')['origins']
            self.assertEqual(origin['verified_successful_compiles'], origin['plan_modules'])
            pins = read(path / 'source-pins.json')
            checked = review(build, name, pins[name], [members])
            if name == HISTORY:
                self.assertEqual(checked, read(EVIDENCE/build/'closed-queries.json'))
            else:
                single = checked_report(path, self.bundles[name])
                self.assertIs(single['closed'], True)
                self.assertEqual(checked['receipt_sha256'], single['receipt_sha256'])
                self.assertEqual(checked['log_sha256'], single['command_log_sha256'])
                self.assertEqual(checked['timings'], [single['timing']])
            count += 1
        self.assertEqual(count, 10)


RECHECK = '--previous' in sys.argv
if __name__ == '__main__':
    if RECHECK:
        sys.argv.remove('--previous')
    unittest.main()
