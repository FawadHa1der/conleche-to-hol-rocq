"""Regression checks for the row-1001 observer replacement and receipt stream."""
import inspect
import unittest
from pathlib import Path

import hol_decoder_fresh as fresh
import hol_decoder_retry_exit as monitor
import hol_knot_decoder_retry as retry
import hol_knot_decoder_schedule as base
import hol_knot_decoder_segment as decoder
import replay_hol_knot as knot


class Retry(unittest.TestCase):
    def test_event_consumption(self):
        self.assertEqual(inspect.getsource(fresh.stream),
                         inspect.getsource(knot.audit_records).replace('def audit_records(', 'def stream('))
        self.assertEqual(inspect.getsource(fresh.audit_records),
                         inspect.getsource(decoder.audit_records).replace('knot.audit_records(', 'stream('))
        self.assertEqual(inspect.getsource(retry.audit_run),
                         inspect.getsource(base.audit_run).replace('decoder.audit_records', 'fresh.audit_records'))
        self.assertEqual(inspect.getsource(retry.reconstruct), inspect.getsource(base.reconstruct))

    def test_observer_only(self):
        rows = base.catalogue()
        names = {r['unit'] for r in rows}
        needed = {u for row in rows[715:1001] for u in row['dependency_units']}
        prior = [r['unit'] for r in rows[:715] if r['order'] not in base.DEFER]
        prior += sorted(needed - names) + [base.irun.AUDITOR, base.irun.TERMINAL]
        bound, bound2 = {}, {}
        p, files, units, opens = base.selection(prior, bound, 1001)
        q, after, modules, flags = retry.selection(prior, bound2, 1001)
        self.assertEqual((p, units, opens), (q, modules, flags))
        key = decoder.AUDITOR.lower() + '.ml'
        self.assertEqual(after.keys(), files.keys())
        self.assertEqual([k for k in after if after[k] != files[k]], [key])
        self.assertEqual(after[key].replace(fresh.REPARSE.encode(), fresh.ORIGINAL.encode()), files[key])
        self.assertEqual(decoder.continuation(p, units), decoder.continuation(q, modules))
        with self.assertRaises(ValueError):
            fresh.observer(files[key] + b' ')
        self.assertLessEqual(bound.items(), bound2.items())
        self.assertEqual({Path(k).name for k in bound2.keys() - bound.keys()},
                         {'hol_knot_decoder_schedule.py', 'hol_knot_decoder_retry.py',
                          'hol_decoder_retry_exit.py', 'hol_decoder_fresh.py'})

    def test_bijections(self):
        tree = ('a', ('v', '?1', ('var', '?1')), ('c', '?2', ('var', '?2')))
        self.assertEqual(fresh.rename(tree, '?1,?2', '?40,?30'),
                         ('a', ('v', '?1', ('var', '?40')), ('c', '?2', ('var', '?30'))))
        for src, dst in [('?1', '?3'), ('?2,?1', '?3,?4'), ('?1,?1', '?3,?4'),
                         ('?1,?2', '?4,?4'), ('?1,?2', '?2,?3'), ('?1,?2', '?4'),
                         ('?1,?2,?3', '?4,?5,?6'), ('?1,?2', '?4,T'), ('?1,?2', '?4,?٥')]:
            with self.subTest(src=src, dst=dst), self.assertRaises(ValueError):
                fresh.rename(tree, src, dst)

    def test_endpoint(self):
        for n in (716, 1000, 1002, True, 1001.0):
            with self.subTest(endpoint=n), self.assertRaises(ValueError):
                retry.check_controls(n, {})
        argv = ['/usr/bin/python3', '-B', '-u', monitor.DRIVER, '--build', '/new']
        for n in retry.ROWS:
            argv.extend([f'--through{n}', f'/old/{n}', '0' * 64])
        argv.extend(['--review-sha256', retry.REV715, '--last', '1001', '--execute'])
        self.assertEqual(monitor._execution(argv).MONITOR, monitor.MONITOR)
        for pos, wrong in [(3, 'verification/cloud/hol_knot_decoder_schedule.py'),
                           (30, '1000'), (31, '--check')]:
            other = list(argv)
            other[pos] = wrong
            with self.subTest(pos=pos), self.assertRaises((ValueError, RuntimeError)):
                monitor._execution(other)


if __name__ == '__main__':
    unittest.main()
