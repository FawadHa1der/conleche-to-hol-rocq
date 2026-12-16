"""Only source-level checks. No proof process or registry access."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import diagnose_fields as app


class Fields(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        pins = {}
        rows, _, providers = app.diag.source_plan(pins)
        external = {u for row in rows[110:152] for u in row['dependency_units']} - {r['unit'] for r in rows}
        prior = sorted({r['unit'] for r in rows[:110]} | external)
        plan = app.src.select(111, 152, prior + [app.ext.knot.ARITH_UNIT, app.ext.knot.TERMINAL], pins)
        files = {r['unit'].lower()+'.ml': app.ext.stage_source(r) for r in plan['ordered_sources']}
        app.ext.wildcards.stage(plan, files)
        cls.source = rows, providers, plan, files, pins, None, None


    def trial(self, candidates=()):
        parts = app.select(self.source, self.source[4].copy(), candidates)
        files, trial = app.render(*parts, None)
        self.assertEqual((len(trial['targets']), len(trial['omitted'])), (14, 10))
        self.assertEqual((len(set(trial['events'])), trial['prerequisite_proofs']), (608, 108))
        self.assertEqual([slot for unit, slot in trial['diagnostic_slots'].values()], list(app.EDGES))
        self.assertFalse(trial['proof_acceptance'] or trial['full_port_complete'])
        for key, (unit, slot) in trial['diagnostic_slots'].items():
            body = files[unit.lower()].decode()
            tag, = [t for t in trial['events'] if t.startswith(unit + ':') and t.endswith(':' + key)]
            export, = [x for x in self.source[2]['expected_exact_exports'] if x['name'] == unit + '.' + key]
            self.assertEqual(body.count(f'chained_check "{tag}" `{export["quotation"]}` {key}'), 1)
            self.assertEqual(body.count('B113_BLOCKED ' + tag), int(bool(app.EDGES[slot])))
        return files, trial

    def test_select(self):
        files, trial = self.trial()
        self.assertEqual(trial['replacements'], [])
        unit = files[app.UNITS[152].lower()].decode()
        self.assertEqual(unit.count('let ' + app.AUX[152] + ' : tactic ='), 3)
        self.assertEqual(unit.count('Some SOURCE_FUEL_MONOTONE_CONSTANT'), 4)

    def test_dependencies(self):
        for slot in ('147_6', '149_3', '152_5', '152_7'):
            with patch.dict(app.EDGES, {slot: ()}), self.assertRaises(ValueError):
                self.trial()

    def test_pins_and_opens(self):
        with patch.object(app, 'SIGNATURE', '0' * 64), self.assertRaises(ValueError):
            self.trial()
        with patch.dict(app.EXTRA, {148: []}), self.assertRaises(ValueError):
            self.trial()

    def test_guards(self):
        for field in ('independent', 'trace'):
            with self.assertRaises(ValueError):
                app.assemble(self.source, **{field: False})

    def test_candidates(self):
        with tempfile.TemporaryDirectory() as folder:
            name = app.UNITS[152].lower() + '.ml'
            path = Path(folder) / name
            original = self.source[3][name].decode()
            proof = next(app.src.QUOTED.finditer(original))
            path.write_text(original[:proof.start(3)] + 'F' + original[proof.end(3):])
            with self.assertRaises(ValueError):
                self.trial([path.parent])
            path.write_text(original.replace(app.AUX[152], 'wrong_helper'))
            with self.assertRaises(ValueError):
                self.trial([path.parent])
            i = original.index(',', proof.end()) + 1
            path.write_text(original[:i] + ' ' + original[i:])
            self.assertEqual(self.trial([path.parent])[1]['replacements'], [proof[1]])
            with self.assertRaises(ValueError):
                self.trial([path.parent, path.parent])


if __name__ == '__main__':
    unittest.main()
