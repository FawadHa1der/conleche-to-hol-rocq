"""Run from the checkout root. No proof tools are invoked."""
from copy import deepcopy
import unittest

from presize_reports import HERE, DIRECT, additions, read, retained, verify


class PresizeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = read(HERE/'comparison.json')
        cls.queries = read(HERE/'queries.json')
        cls.prior = read(HERE.parent/'agua-worker-pins-build-v3/coverage.json')

    def test_preview(self):
        result = verify()
        self.assertTrue(result['source_only'])
        self.assertFalse(result['recursive_kernel_checked'])
        self.assertEqual(result['group_sha256'],
                         '7db36566a35e15d3c378c5803bc8bd692b0ec05d86447c4d57113c5bda9b30f8')
        self.assertEqual(sum(result['groups'].values()), 1715)
        self.assertEqual(len(result['groups']), 20)

    def test_changed_worker_order(self):
        for key in DIRECT:
            changed = deepcopy(self.plan)
            changed['groups'][key].reverse()
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                additions(changed, self.queries)

    def test_different_x64_manifest(self):
        for key, value in [('files', 11), ('names', 72), ('proof_acceptance', True),
                           ('report_sha256', '0'*64), ('report', DIRECT[1])]:
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                additions(self.plan, dict(self.queries, **{key: value}))

    def test_wrong_source(self):
        plan = deepcopy(self.plan)
        plan['groups']['X64DriverNumericPresize'][0] = plan['groups'][DIRECT[0]][0]
        with self.assertRaises(RuntimeError):
            additions(plan, self.queries)

    def test_reused_provenance(self):
        retained(self.prior, deepcopy(self.prior))
        for key, record in self.prior['reports'].items():
            for field in record:
                changed = deepcopy(self.prior)
                changed['reports'][key][field] += ' '
                with self.subTest(key=key, field=field), self.assertRaises(RuntimeError):
                    retained(self.prior, changed)


if __name__ == '__main__':
    unittest.main()
