"""Pure source-contract negatives; no ML/HOL/compiler/lock operations."""
import copy
import importlib.util
from pathlib import Path
import unittest

SCRIPT = Path(__file__).parent / 'evidence/graphrec-tag-return-source-v1/prepare.py'
SPEC = importlib.util.spec_from_file_location('graphrec_tag_return_prepare', SCRIPT)
PREP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PREP)


class TagReturnSourceContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = PREP.SOURCE.read_text()
        cls.statement = PREP.STATEMENT.read_text()

    def reject(self, text, expected):
        with self.assertRaisesRegex(ValueError, expected):
            PREP.verify_source(text, self.statement)

    def test_reviewed_exact_statement(self):
        result = PREP.verify_source(self.source, self.statement)
        self.assertEqual(result['statement_sha256'],
                         '5c54f054db2a313f1244dcead629a68471dc74523c6b295f90c7c74e696e9049')
        self.assertEqual(len(result['non_core_proof_references']), 15)

    def test_added_endpoint_premise_rejected(self):
        self.reject(self.source.replace('SetTheory S /\\ EnvModel_pred',
                    'GraphRecKit endpoint /\\ SetTheory S /\\ EnvModel_pred', 1), 'statement changed')

    def test_deleted_explicit_level_metadata_rejected(self):
        self.reject(self.source.replace(' cv_lparams cv=source_lfpLparams D /\\\n', '', 1),
                    'statement changed')

    def test_universal_indices_rejected(self):
        self.reject(self.source.replace(' ?indices.', ' !indices.', 1), 'statement changed')

    def test_added_axiom_rejected(self):
        self.reject(self.source + '\nlet unsafe = new_axiom `F`;;\n', 'axiom/definition/escape')

    def test_missing_explicit_value_namespace_rejected(self):
        self.reject(self.source.replace('open Source_hole_spines;;\n', '', 1), 'namespace changed')

    def test_unrecorded_non_core_reference_rejected(self):
        self.reject(self.source.replace('ARITH_TAC;', 'ASM_MESON_TAC[SOURCE_UNKNOWN];', 1),
                    'proof reference set changed')

    def test_duplicate_export_rejected(self):
        row = ' "SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE",SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE'
        self.reject(self.source.replace(row + '];;', row + ';\n' + row + '];;', 1), 'export array changed')

    def test_missing_closed_export_guard_rejected(self):
        self.reject(self.source.replace('hyp th<>[] || frees(concl th)<>[]', 'false', 1),
                    'closed-export guard missing')


class ConservativeOrderContract(unittest.TestCase):
    def setUp(self):
        self.parent = {
            'units': [{'unit': 'A', 'conservative_dependencies': ['Core']}],
            'historical_reference_baseline_units': ['Core'],
            'conservative_topological_order_not_launch_order': ['A'],
        }
        self.node = {'unit': 'B', 'conservative_dependencies': ['Core', 'A']}

    def test_append_preserves_parent(self):
        before = copy.deepcopy(self.parent)
        self.assertEqual(PREP.verify_order(self.parent, self.node), ['A', 'B'])
        self.assertEqual(self.parent, before)

    def test_unknown_dependency_rejected(self):
        self.node['conservative_dependencies'].append('Unknown')
        with self.assertRaisesRegex(ValueError, 'unknown or later'):
            PREP.verify_order(self.parent, self.node)

    def test_self_dependency_rejected(self):
        self.node['conservative_dependencies'].append('B')
        with self.assertRaisesRegex(ValueError, 'unknown or later'):
            PREP.verify_order(self.parent, self.node)

    def test_duplicate_unit_rejected(self):
        self.node['unit'] = 'A'
        with self.assertRaisesRegex(ValueError, 'duplicate unit'):
            PREP.verify_order(self.parent, self.node)

    def test_parent_missing_order_rejected(self):
        self.parent['conservative_topological_order_not_launch_order'] = []
        with self.assertRaisesRegex(ValueError, 'does not cover'):
            PREP.verify_order(self.parent, self.node)


if __name__ == '__main__':
    unittest.main()
