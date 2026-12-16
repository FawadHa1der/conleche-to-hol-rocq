"""Validate ordered OCaml compilation groups without invoking the toolchain."""
from pathlib import Path
import unittest

import replay_hol_knot as knot

BUILD = Path('/build')


def commands(names):
    units = names + ['Audit', 'End']
    rows = [dict(label='bootstrap', outputs=['boot.cmo'])]
    for name in units:
        base = name.lower()
        rows.append(dict(label='compile_' + name, seconds=90,
                         command=['env', '-i', '/bin/ocamlc', '-I', '/build', '-pp', 'tool',
                                  '-c', base + '.ml', '-o', base + '.cmo'],
                         outputs=[str(BUILD / (base + suffix)) for suffix in ('.cmo', '.cmi')]))
    rows.extend(dict(label=n, outputs=[]) for n in ('link', 'ocamlobjinfo', 'ocamlrun'))
    return rows, units


class Groups(unittest.TestCase):
    def test_order_and_controls(self):
        jobs, names = commands(['First', 'Second', 'Third'])
        got = knot.batch_sources(BUILD, jobs, names)
        self.assertEqual(got[:1] + got[-5:], jobs[:1] + jobs[-5:])
        self.assertEqual(len(got), 7)
        self.assertEqual(got[1]['command'], jobs[1]['command'][:-4] +
                         ['-c', 'first.ml', 'second.ml', 'third.ml'])
        self.assertEqual(got[1]['outputs'], sum([r['outputs'] for r in jobs[1:4]], []))
        self.assertEqual(got[1]['seconds'], 90)
        self.assertEqual(got[1]['label'], 'compile_First_through_Third')

    def test_no_crossing_incompatible_flags(self):
        for key, arg in [('command', ['-open', 'Aux']), ('command', ['-I', '/tmp']),
                         ('command', ['-pp', 'extra']), ('seconds', 30)]:
            jobs, names = commands(['First', 'Second', 'Third'])
            if key == 'command':
                jobs[2]['command'][3:3] = arg
            else:
                jobs[2][key] = arg
            self.assertEqual(knot.batch_sources(BUILD, jobs, names), jobs)

    def test_bounded_group_size(self):
        jobs, names = commands(['Test_' + str(i) for i in range(33)])
        got = knot.batch_sources(BUILD, jobs, names)
        self.assertEqual([len(r['outputs']) for r in got[1:-5]], [32, 32, 2])
        self.assertEqual(got[3], jobs[33])

    def test_invalid_inputs_or_outputs(self):
        for key, change in [('command', ['ocamlc', '-c', 'second.ml', '-o', 'first.cmo']),
                            ('outputs', ['/build/first.cmo']), ('label', 'compile_Other')]:
            jobs, names = commands(['First', 'Second'])
            jobs[1][key] = change
            with self.assertRaisesRegex(ValueError, 'unexpected OCaml'):
                knot.batch_sources(BUILD, jobs, names)
        for names in (['First', 'First'], ['First', 'FIRST'], ['First', 'F/X']):
            with self.assertRaises(ValueError):
                knot.batch_sources(BUILD, *commands(names))

    def test_distinct_outputs(self):
        jobs, names = commands(['First', 'Second'])
        jobs[-3]['outputs'] = jobs[1]['outputs'][:1]
        with self.assertRaisesRegex(ValueError, 'output selection'):
            knot.batch_sources(BUILD, jobs, names)


if __name__ == '__main__':
    unittest.main()
