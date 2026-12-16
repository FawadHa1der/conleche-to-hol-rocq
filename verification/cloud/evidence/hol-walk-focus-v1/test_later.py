"""Check source selection and trace guards without executing a proof."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import diagnose_later as app


# Counts include the two datatype bindings in row 142.
COUNTS = {
    'memo': (8, 21, 0), 'params': (14, 33, 0), 'resolve': (12, 68, 0),
    'walk': (18, 80, 0), 'split': (5, 120, 5), 'sweep': (23, 165, 5),
    'all': (37, 519, 38),
}


class Walks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pins = {}
        rows, _, providers = app.diag.source_plan(pins)
        external = {u for row in rows[110:144] for u in row['dependency_units']} - {r['unit'] for r in rows}
        prior = sorted({r['unit'] for r in rows[:110]} | external)
        plan = app.src.select(111, 144, prior + [app.ext.knot.ARITH_UNIT, app.ext.knot.TERMINAL], pins)
        files = {r['unit'].lower()+'.ml': app.ext.stage_source(r) for r in plan['ordered_sources']}
        app.ext.wildcards.stage(plan, files)
        cls.source = rows, providers, plan, files, pins, None, None

    def trial(self, case, candidates=()):
        pins = self.source[4].copy()
        pre, post, trial, opens = app.select(case, self.source, pins, candidates)
        _, files, t = app.render_units(self.source[2], pre, post, trial, opens, None, pins)
        text = b'\n'.join(s for s in files.values() if s).decode()
        exports = [q for q in self.source[2]['expected_exact_exports']
                   if q['unit'] in {app.UNITS[i] for i in app.CASES[case]}]
        self.assertEqual(t['targets'], [q['name'] for q in exports])
        self.assertFalse(t['omitted'] or t['proof_acceptance'] or t['full_port_complete'])
        self.assertTrue(t['trace'] and t['independent'])
        self.assertEqual(len(t['events']), len(set(t['events'])))
        self.assertEqual((len(t['targets']), len(t['events']), t['prerequisite_proofs']), COUNTS[case])
        self.assertEqual(text.count('B113_END'), 1)
        self.assertEqual(text.count('failwith "incomplete core diagnosis"'), 1)
        self.assertEqual(text.count('chained_check "'), t['prerequisite_proofs'] + len(exports))
        for item in exports:
            key = item['local_name']
            unit, slot = t['diagnostic_slots'][key]
            row, n = map(int, slot.split('_'))
            tag, = [e for e in t['events'] if e.startswith(unit + ':') and e.endswith(':' + key)]
            self.assertEqual(unit, item['unit'])
            self.assertEqual(text.count('B113_FAIL ' + tag + ' '), 1)
            self.assertEqual(text.count('B113_BLOCKED ' + tag), int(bool(app.EDGES[row][n-1])))
            self.assertEqual(text.count(f'chained_check "{tag}" `{item["quotation"]}` {key}'), 1)
        return t

    def test_rosters(self):
        self.assertEqual(COUNTS.keys(), app.CASES.keys())
        for case in COUNTS:
            with self.subTest(case=case):
                self.trial(case)

    def test_prerequisites(self):
        with patch.dict(app.PINS, {'walk': '0' * 64}), self.assertRaises(ValueError):
            self.trial('walk')
        with patch.dict(app.EDGES, {138: ((),)*8}), self.assertRaises(ValueError):
            self.trial('memo')

    def test_trace_and_guards(self):
        for kwargs in ({'independent': False}, {'trace': False}):
            with self.assertRaises(ValueError):
                app.assemble('all', self.source, **kwargs)

    def test_quotation_and_duplicates(self):
        with tempfile.TemporaryDirectory() as folder:
            name = app.UNITS[138].lower() + '.ml'
            path = Path(folder) / name
            text = self.source[3][name].decode()
            proof = next(m for m in app.src.QUOTED.finditer(text) if m[2].startswith('prove'))
            i = proof.start(3)
            path.write_text(text[:i] + 'F' + text[proof.end(3):])
            with self.assertRaises(ValueError):
                self.trial('memo', [path.parent])
            i = text.index(',', proof.end()) + 1
            path.write_text(text[:i] + ' ' + text[i:])
            self.assertEqual(self.trial('memo', [path.parent])['replacements'], [proof[1]])
            with self.assertRaises(ValueError):
                self.trial('memo', [path.parent, path.parent])


if __name__ == '__main__':
    unittest.main()
