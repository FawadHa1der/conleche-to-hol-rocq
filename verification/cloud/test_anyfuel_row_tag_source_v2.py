"""Pure exact-statement/namespace/witness negatives; never execute proof tools."""
import copy
import importlib.util
from pathlib import Path
import re
import unittest

SCRIPT = Path(__file__).parent / 'evidence/anyfuel-row-tag-source-v2/prepare.py'
SPEC = importlib.util.spec_from_file_location('anyfuel_row_tag_prepare', SCRIPT)
PREP = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PREP)


def change_helper(text, name, old, new):
    for match in re.finditer(r'MP_TAC\(SPECL\[(.*?)\]\s*(SOURCE_[A-Z0-9_]+)\)', text, re.S):
        if match[2] == name:
            if old not in match[1]:
                raise ValueError('test old helper argument missing')
            return text[:match.start(1)] + match[1].replace(old, new, 1) + text[match.end(1):]
    raise ValueError('test helper missing')


class RowTagSourceContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = PREP.SOURCE.read_text()
        cls.statement = PREP.STATEMENT.read_text()

    def reject(self, text, reason):
        with self.assertRaisesRegex(ValueError, reason):
            PREP.verify_source(text, self.statement)

    def test_exact_approved_source(self):
        result = PREP.verify_source(self.source, self.statement)
        self.assertEqual(result['quoted_term_sha256'], PREP.TERM_SHA)
        self.assertEqual([x['argument_count'] for x in result['explicit_helper_specializations']],
                         [13, 17, 16, 9, 18])
        self.assertEqual(len(result['non_core_proof_references']), 19)

    def test_added_grading_premise_rejected(self):
        self.reject(self.source.replace('SetTheory S /\\ source_containerHistoryState',
                    'GradedDenoted S cval env endpoint phi base /\\ SetTheory S /\\ source_containerHistoryState', 1),
                    'statement changed')

    def test_fixed_fuel_statement_rejected(self):
        self.reject(self.source.replace('source_pureKnot mode anyFuel', 'source_core mode', 1),
                    'statement changed')

    def test_missing_owner_rejected(self):
        self.reject(self.source.replace('open Source_constants;;\n', '', 1), 'namespace changed')

    def test_different_row_index_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_STORED_REC_GENERATED_SIGNATURE', '`j:num`', '`otherj:num`'),
                    'helper arguments/order changed')

    def test_different_row_value_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_STORED_REC_GENERATED_SIGNATURE',
                    '`row:constant_val#source_target_major#kexpr list`',
                    '`otherrow:constant_val#source_target_major#kexpr list`'), 'helper arguments/order changed')

    def test_different_current_fuel_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA',
                    '`anyFuel:num`', '`otherFuel:num`'), 'helper arguments/order changed')

    def test_different_pass_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_CONTAINER_EXECUTED_CALL_MEMBER',
                    '`q:source_block_pass`', '`otherq:source_block_pass`'), 'helper arguments/order changed')

    def test_unrelated_former_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_CONTAINER_CLASS_CALL_RECORD',
                    '`cv:constant_val`', '`othercv:constant_val`'), 'helper arguments/order changed')

    def test_unrelated_caps_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE',
                    '`caps:ind_caps`', '`othercaps:ind_caps`'), 'helper arguments/order changed')

    def test_nonempty_base_rejected(self):
        self.reject(change_helper(self.source, 'SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE',
                    '`\\i:num. st_empty S`', '`rho:num->V`'), 'helper arguments/order changed')

    def test_added_axiom_rejected(self):
        self.reject(self.source + '\nlet bad = new_axiom `F`;;\n', 'axiom/definition/bare-assumption')

    def test_bare_assumption_rejected(self):
        self.reject(self.source + '\nlet bad = ASSUME `F`;;\n', 'axiom/definition/bare-assumption')

    def test_unrecorded_proof_value_rejected(self):
        self.reject(self.source.replace('GEM_LEGACY];', 'GEM_LEGACY;SOURCE_UNKNOWN];', 1),
                    'proof reference set changed')

    def test_duplicate_export_rejected(self):
        row = ' "' + PREP.EXPORT + '",' + PREP.EXPORT
        self.reject(self.source.replace(row + '];;', row + ';\n' + row + '];;', 1), 'export array changed')

    def test_missing_closed_guard_rejected(self):
        self.reject(self.source.replace('hyp th<>[] || frees(concl th)<>[]', 'false', 1),
                    'closed-export guard missing')

    def test_second_former_choice_rejected(self):
        self.reject(self.source.replace('X_CHOOSE_THEN `cv:constant_val`',
                    'X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `cv:constant_val`)', 1),
                    'selected former witnesses changed')

    def test_missing_class_normalization_rejected(self):
        self.reject(self.source.replace(
                    'UNDISCH_TAC `source_getDefault(source_readClasses(source_passReading q))j 0=c`',
                    'ALL_TAC', 1), 'row class normalization missing')


class RowTagConservativeOrder(unittest.TestCase):
    def setUp(self):
        self.parent = {'units': [{'unit': 'A', 'conservative_dependencies': ['Core']}],
                       'conservative_topological_order_not_launch_order': ['A'],
                       'historical_reference_baseline_units': ['Core']}
        self.node = {'unit': 'B', 'conservative_dependencies': ['A', 'Core']}

    def test_parent_preserved(self):
        old = copy.deepcopy(self.parent)
        self.assertEqual(PREP.verify_order(self.parent, self.node), ['A', 'B'])
        self.assertEqual(self.parent, old)

    def test_unknown_dependency_rejected(self):
        self.node['conservative_dependencies'].append('Missing')
        with self.assertRaisesRegex(ValueError, 'unknown or later'):
            PREP.verify_order(self.parent, self.node)

    def test_forward_dependency_rejected(self):
        self.node['conservative_dependencies'].append('B')
        with self.assertRaisesRegex(ValueError, 'unknown or later'):
            PREP.verify_order(self.parent, self.node)

    def test_duplicate_unit_rejected(self):
        self.node['unit'] = 'A'
        with self.assertRaisesRegex(ValueError, 'duplicate unit'):
            PREP.verify_order(self.parent, self.node)

    def test_missing_order_rejected(self):
        self.parent['conservative_topological_order_not_launch_order'] = []
        with self.assertRaisesRegex(ValueError, 'count mismatch'):
            PREP.verify_order(self.parent, self.node)


class PrerequisiteClosure(unittest.TestCase):
    def test_minimal_order_and_known_boundary(self):
        graph = {'Target': ['New', 'Old'], 'New': ['Core']}
        self.assertEqual(PREP.closure_order('Target', {'Old', 'Core'}, graph), ['New', 'Target'])

    def test_shared_prerequisite_once(self):
        graph = {'Target': ['A', 'B'], 'A': ['Shared'], 'B': ['Shared'], 'Shared': []}
        self.assertEqual(PREP.closure_order('Target', set(), graph), ['Shared', 'A', 'B', 'Target'])

    def test_unknown_prerequisite_rejected(self):
        with self.assertRaisesRegex(ValueError, 'unknown prerequisite'):
            PREP.closure_order('Target', set(), {'Target': ['Missing']})

    def test_cycle_rejected(self):
        with self.assertRaisesRegex(ValueError, 'dependency cycle'):
            PREP.closure_order('Target', set(), {'Target': ['A'], 'A': ['Target']})


if __name__ == '__main__':
    unittest.main()
