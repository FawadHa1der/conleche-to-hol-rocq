"""Negative controls for additions to the original capacity assumption roster."""
import copy
import unittest

from pin_reports import (COMBINED, DIRECT, HERE, extend, read, reports, run)


class TestPinReports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.previous = reports.roster()
        cls.added = read(HERE / 'comparison.json')['groups']
        cls.manifest = read(HERE / 'queries.json')

    def test_preview(self):
        summary = run()
        self.assertTrue(summary['source_only'])
        self.assertFalse(summary['recursive_kernel_checked'])
        self.assertEqual(summary['group_sha256'],
                         '851513957336958fb018e5e1ef1ba0dd36a4242eee83b192a6bfbc17b4793283')
        for key, count in zip((*DIRECT, COMBINED), (25, 23, 52)):
            self.assertEqual(summary['groups'][key], count)

    def test_group_reordering(self):
        for key in self.added:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                additions = copy.deepcopy(self.added)
                additions[key].reverse()
                extend(self.previous, additions, self.manifest)

    def test_misassigned_bank(self):
        additions = copy.deepcopy(self.added)
        a, b = (additions[k] for k in DIRECT)
        a[0], b[0] = b[0], a[0]
        with self.assertRaises(RuntimeError):
            extend(self.previous, additions, self.manifest)

    def test_duplicate_previous(self):
        prior = copy.deepcopy(self.previous)
        prior[reports.WORKER][-1] = self.added[DIRECT[1]][0]
        with self.assertRaises(RuntimeError):
            extend(prior, self.added, self.manifest)

    def test_different_manifest(self):
        for key, bad in [('files', 3), ('names', 51), ('proof_acceptance', True),
                         ('report_sha256', '0'*64), ('report', DIRECT[0])]:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                extend(self.previous, self.added, dict(self.manifest, **{key: bad}))


if __name__ == '__main__':
    unittest.main()
