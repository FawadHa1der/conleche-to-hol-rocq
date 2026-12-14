"""Origin and structural checks for the finite-set dependency, without running HOL."""
import json
import os
from pathlib import Path
import tempfile
import unittest

import hol_set_sources as sets

ARCHIVE = Path(os.environ.get('HOL_LIGHT_SOURCE_ARCHIVE',
                              json.loads(sets.RECOVERY.read_bytes())['archive']))


class Archive(unittest.TestCase):
    def test_bad_archive_is_rejected_before_extraction(self):
        with tempfile.TemporaryDirectory() as folder:
            wrong = Path(folder) / 'wrong.tar.xz'
            wrong.write_bytes(b'not the release')
            pins = {}
            with self.assertRaisesRegex(ValueError, 'changed source input'):
                sets.prepare(pins, wrong)
            self.assertEqual(pins, {})


@unittest.skipUnless(ARCHIVE.is_file(), 'set HOL_LIGHT_SOURCE_ARCHIVE to the pinned release')
class Sets(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = {}
        cls.plan, cls.source = sets.prepare(cls.inputs, ARCHIVE)

    def test_exact_pins(self):
        self.assertEqual(self.plan['inputs'], self.inputs)
        self.assertEqual(self.plan['source_sha256'], sets.digest(self.source))
        self.assertEqual(self.inputs[str(ARCHIVE.resolve())],
                         json.loads(sets.RECOVERY.read_bytes())['archive_sha256'])
        self.assertFalse(self.plan['proof_acceptance'])
        self.assertFalse(self.plan['full_port_complete'])

    def test_registrations(self):
        ind, = self.plan['expected_inductive_bindings']
        self.assertEqual(ind['head'], 'FINITE')
        self.assertEqual(ind['witnesses'], ['Hol_knot_sets.FINITE_' + n
                                           for n in ('RULES', 'INDUCT', 'CASES')])
        declared = self.plan['expected_exact_declaration_bindings']
        self.assertEqual(len(declared), 26)
        self.assertEqual([r['head'] for r in declared if r['kind'] == 'new_recursive_definition'],
                         ['FINREC'])
        self.assertEqual(self.plan['expected_new_constants'][-3:], ['FINREC', 'ITSET', 'CARD'])
        self.assertEqual(len(self.plan['expected_exact_exports']), 7)

    def test_missing_definition_or_lemma(self):
        for old in (b'let FINREC =', b'let FINITE_RULES,', b'let CARD_CLAUSES ='):
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'registrations'):
                sets.bindings(self.source.replace(old, b'let CHANGED'))


if __name__ == '__main__':
    unittest.main()
