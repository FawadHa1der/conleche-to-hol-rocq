"""Reject changes to the two query manifests, ABI imports and command range."""
import json
from unittest.mock import patch
import unittest
import check_merge as m


class Comparison(unittest.TestCase):
    def test_inputs(self):
        read = m.c.read

        def rejected(p, mutate):
            data = json.loads(read(p))
            mutate(data)
            with self.subTest(path=p), patch.object(m.c, 'read', side_effect=lambda f, *a:
                    m.c.encode(data) if p == f else read(f, *a)), self.assertRaises(ValueError):
                m.review()

        rejected(m.here / 'queries.json', lambda d: next(iter(d['queries'].values())).reverse())
        rejected(m.here / 'queries.json', lambda d: d.update(names=31))
        rejected(m.drafts[-1] / 'dependency-expansion.json', lambda d: d.pop('AguaLNumericChecker'))
        rejected(m.here / 'delta.json', lambda d: d['targets'].pop(0))
        rejected(m.here / 'delta.json', lambda d: d['changed'].pop('X64DriverCheckAComparison'))
        for folder in m.drafts:
            rejected(folder / 'queries.json', lambda d: d['queries'].popitem())

    def test_range(self):
        src = m.c.read(m.rocq / (m.name + '.v'))
        start, end = src.index(b'Print Assumptions '), len(src.rstrip())
        success = ('Closed under the global context\n'
                   f'Chars {start} - {end} [Print~Assumptions~ConLeche....] 1.0 secs (1.u,0.s)\n').encode()
        self.assertTrue(m.c.closed(success, src)['closed'])
        for data in (success + success, b'Axioms:\n' + success,
                     success.replace(str(end).encode(), str(end-1).encode())):
            with self.assertRaises(ValueError):
                m.c.closed(data, src)


if __name__ == '__main__':
    unittest.main()
