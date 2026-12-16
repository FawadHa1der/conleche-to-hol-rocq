"""Adversarial source, staging and trace tests. No OCaml process is started."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_pins as run


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Predecessor(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.root = root
        (root / 'command.log').write_bytes(b'log')
        (root / 'knot-audit.json').write_bytes(b'report')
        staged = {run.ext.BOOT: b'prefix', 'a.cmi': b'first', 'a.cmo': b'second'}
        self.files = staged.copy()
        staged.update({'b.cmi': b'third', 'b.cmo': b'fourth'})
        for name, data in staged.items():
            (root / name).write_bytes(data)
        data = json.dumps(dict(baseline_units=['Base'], loaded_units=['A', 'B'],
                               inputs={str(root / n): digest(v) for n, v in staged.items()},
                               commands=[dict(attempt=str(root))])).encode()
        (root / 'knot-result.json').write_bytes(data)
        self.digest = digest(data)
        self.review = dict(first=111, last=166, result_sha256=self.digest, audit_reproduced=True,
                           runtime_log_sha256=digest(b'log'), audit_sha256=digest(b'report'))
        self.inputs = {}

    def replay(self):
        return run.previous_objects(self.root, self.digest, self.review, ['Base'], ['A', 'B'],
                                    self.files, self.inputs)

    def test_exact_objects(self):
        self.assertEqual(self.replay(), self.root / 'command.log')
        self.assertEqual(self.files['b.cmo'], b'fourth')
        self.assertEqual(self.inputs[str(self.root / 'b.cmi')], digest(b'third'))

    def test_bad_earlier_bytes(self):
        self.files['a.cmo'] = b'wrong'
        with self.assertRaisesRegex(ValueError, 'earlier object changed'):
            self.replay()

    def test_missing_audit_and_short_prefix(self):
        for key, value in [('audit_reproduced', False), ('last', 165), ('result_sha256', '0'*64)]:
            with self.subTest(field=key), patch.dict(self.review, {key: value}):
                with self.assertRaises(ValueError):
                    self.replay()

    def test_hash_changes(self):
        for name in ('command.log', 'knot-result.json', 'knot-audit.json', run.ext.BOOT,
                     'a.cmi', 'a.cmo', 'b.cmi', 'b.cmo'):
            path = self.root / name
            original = path.read_bytes()
            with self.subTest(name=name):
                path.write_bytes(original + b'!')
                with self.assertRaises(ValueError):
                    self.replay()
                path.write_bytes(original)

    def test_no_foreign_object_links(self):
        path = self.root / 'b.cmi'
        path.rename(self.root / 'elsewhere')
        path.symlink_to(self.root / 'elsewhere')
        with self.assertRaisesRegex(ValueError, 'aliased'):
            self.replay()


class Replay(unittest.TestCase):
    before = ('STAGE3_END\nKNOT_COMPLETE\nNEXT_BEGIN\nHSET_END\n'
              'CLOUD_STAGE2_STATE_END\tAFTER_SETS\t0\t0\t0\t0\t0\n'
              'NEXT_LOADING\tA\nNEXT_END\n'
              'CLOUD_STAGE2_STATE_END\tNEXT\t0\t0\t0\t0\t0\n')
    after = (before + 'PINS_BEGIN\nHABS_END\tBEFORE\t2\nPINS_LOADING\tB\n'
             'PINS_UNITS\tB\tA\tB\nCLOUD_STAGE2_STATE_END\tPINS\t0\t0\t0\t0\t0\n')

    def test_preserve_all_new_records(self):
        with patch.object(run.knot, 'final_state', side_effect=lambda _, name: name):
            old, new, rows = run.records(self.before, self.after)
        self.assertEqual((old, new), ('NEXT', 'PINS'))
        self.assertEqual(rows, [['HABS_END', 'BEFORE', '2'], ['PINS_LOADING', 'B'],
                                ['PINS_UNITS', 'B', 'A', 'B']])

    def test_reject_truncation_changed_prefix_and_extra_events(self):
        for bad in (self.after[:-1], self.after.replace('HSET_END', 'HSET_OTHER'),
                    self.after.replace('KNOT_COMPLETE', 'KNOT_OTHER'),
                    self.after.replace('NEXT_END', 'HABS_EXTRA\nNEXT_END'),
                    self.after + 'PINS_END\n', self.after.replace('PINS_BEGIN', 'PINS_OTHER'),
                    self.after.replace('PINS_BEGIN', 'PINS_BEGIN\nPINS_BEGIN'),
                    self.after.replace('NEXT_LOADING', 'Exception: bad\nNEXT_LOADING')):
            with self.subTest(text=bad), patch.object(run.knot, 'final_state', return_value={}):
                with self.assertRaises(ValueError):
                    run.records(self.before, bad)

    def test_schedule(self):
        def job(name, syntax):
            return dict(label='compile_' + name, seconds=30,
                        command=['ocamlc'] + (['-pp', 'tool'] if syntax else []) +
                        ['-c', 'a.ml', '-o', 'a.cmo'])
        jobs = [job('Base', False), job(run.ext.AUDITOR, True), job(run.ext.TERMINAL, False),
                {'label': 'link'}, {'label': 'ocamlobjinfo'}, {'label': 'ocamlrun', 'seconds': 2400}]
        units = ['Added', run.pins.AUDITOR, run.pins.TERMINAL]
        got = run.schedule(Path('/preview'), jobs, units, {'Added': ['Earlier']})
        self.assertEqual(got[1]['command'][1:5], ['-open', 'Earlier', '-pp', 'tool'])
        self.assertIn('-pp', got[2]['command'])
        self.assertNotIn('-pp', got[3]['command'])
        self.assertEqual(got[-3:], jobs[-3:])
        with self.assertRaises(ValueError):
            run.schedule(Path('/preview'), jobs, units, {})

    def test_reject_missing_or_incomplete_origins(self):
        for argv in (['--execute'], ['--through166', '.', 'x'], ['--through110', '.', 'y']):
            with patch('sys.argv', ['test', '--build', '/preview', *argv]):
                with self.assertRaisesRegex(ValueError, 'both reviewed'):
                    run.main()


if __name__ == '__main__':
    unittest.main()
