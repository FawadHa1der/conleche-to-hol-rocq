"""Pure ownership/partition regressions; never compile or run HOL."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hol_export_ownership_v1 as owner


class OwnershipTests(unittest.TestCase):
    def setUp(self):
        self.source = 'let fixture_theorems=["FIRST",FIRST; "SECOND",SECOND];;\n'
        self.sources = {'Fixture': self.source}
        self.direct = 'let actual_exports = Fixture.fixture_theorems\n'
        self.qualified = ('let selected = List.concat [\n'
                          ' List.map (fun (name,th) -> ("Fixture." ^ name,th)) Fixture.fixture_theorems;\n ]\n')
        self.ledger = [{'name': 'FIRST', 'conclusion_hex': '4341'}, {'name': 'SECOND', 'conclusion_hex': '4342'}]

    def assigned(self):
        return owner.assign_exports(self.direct, 'actual_exports', self.sources, self.ledger)

    def rows(self):
        assigned = self.assigned()
        return [{'unit': 'Fixture', 'exact_export_names': [r['name'] for r in assigned],
                 'exact_export_bindings': copy.deepcopy(assigned)}]

    def test_unqualified_names_preserved_with_explicit_source_owner(self):
        result = self.assigned()
        self.assertEqual([r['name'] for r in result], ['FIRST', 'SECOND'])
        self.assertEqual([r['source_binding'] for r in result], ['Fixture.FIRST', 'Fixture.SECOND'])
        self.assertEqual({r['name_format'] for r in result}, {'unqualified'})
        owner.verify_partition(self.rows(), self.ledger, result)

    def test_qualified_names_come_from_literal_producer(self):
        ledger = [{**r, 'name': 'Fixture.' + r['name']} for r in self.ledger]
        result = owner.assign_exports(self.qualified, 'selected', self.sources, ledger)
        self.assertEqual([r['name'] for r in result], ['Fixture.FIRST', 'Fixture.SECOND'])
        self.assertEqual({r['name_format'] for r in result}, {'qualified'})

    def test_v1_empty_stage1_ownership_regression_rejected(self):
        rows = [{'unit': 'Fixture', 'exact_export_names': [], 'exact_export_bindings': []}]
        with self.assertRaisesRegex(ValueError, 'exact ledger partition'):
            owner.verify_partition(rows, self.ledger, self.assigned())

    def test_invented_prefix_for_unqualified_ledger_rejected(self):
        ledger = [{**r, 'name': 'Fixture.' + r['name']} for r in self.ledger]
        with self.assertRaisesRegex(ValueError, 'names/order'):
            owner.assign_exports(self.direct, 'actual_exports', self.sources, ledger)

    def test_dropped_prefix_for_qualified_ledger_rejected(self):
        with self.assertRaisesRegex(ValueError, 'names/order'):
            owner.assign_exports(self.qualified, 'selected', self.sources, self.ledger)

    def test_changed_printed_owner_rejected(self):
        with self.assertRaisesRegex(ValueError, 'qualifier'):
            owner.assign_exports(self.qualified.replace('"Fixture."', '"Other."'), 'selected', self.sources, self.ledger)

    def test_unknown_source_owner_rejected(self):
        with self.assertRaisesRegex(ValueError, 'ownership set'):
            owner.assign_exports(self.direct.replace('Fixture.', 'Other.'), 'actual_exports', self.sources, self.ledger)

    def test_missing_or_duplicate_producer_binding_rejected(self):
        for text in ('', self.direct + self.direct):
            with self.assertRaisesRegex(ValueError, 'producer binding'):
                owner.assign_exports(text, 'actual_exports', self.sources, self.ledger)

    def test_missing_duplicate_reordered_ledger_names_rejected(self):
        for ledger in (self.ledger[:1], self.ledger + self.ledger[:1], self.ledger[::-1]):
            with self.assertRaisesRegex(ValueError, 'names/order'):
                owner.assign_exports(self.direct, 'actual_exports', self.sources, ledger)

    def test_malformed_conclusion_rejected(self):
        for encoded in ('', 'a', 'gg', 'AB', None):
            ledger = copy.deepcopy(self.ledger)
            ledger[0]['conclusion_hex'] = encoded
            with self.assertRaisesRegex(ValueError, 'conclusion encoding'):
                owner.assign_exports(self.direct, 'actual_exports', self.sources, ledger)

    def test_unsupported_or_duplicate_source_array_rejected(self):
        for text in (self.source + self.source, 'let fixture_theorems = other_theorems;;'):
            with self.assertRaises(ValueError):
                owner.assign_exports(self.direct, 'actual_exports', {'Fixture': text}, self.ledger)
        for text in ('let fixture_theorems=["FIRST",FIRST; unknown_expression];;',
                     'let fixture_theorems=["FIRST",FIRST;"FIRST",SECOND];;'):
            with self.assertRaises(ValueError):
                owner.assign_exports(self.direct, 'actual_exports', {'Fixture': text}, self.ledger)

    def test_partition_dropped_duplicated_reassigned_and_reformatted_exports_rejected(self):
        for mutation in ('drop', 'duplicate', 'owner', 'format', 'binding', 'name_list', 'conclusion'):
            rows = self.rows()
            if mutation == 'drop':
                rows[0]['exact_export_bindings'].pop()
            elif mutation == 'duplicate':
                rows[0]['exact_export_bindings'].append(rows[0]['exact_export_bindings'][0])
            elif mutation == 'owner':
                rows[0]['exact_export_bindings'][0]['source_unit'] = 'Other'
            elif mutation == 'format':
                rows[0]['exact_export_bindings'][0]['name_format'] = 'qualified'
            elif mutation == 'binding':
                rows[0]['exact_export_bindings'][0]['source_binding'] = 'Fixture.OTHER'
            elif mutation == 'name_list':
                rows[0]['exact_export_names'] = []
            elif mutation == 'conclusion':
                rows[0]['exact_export_bindings'][0]['conclusion_sha256'] = '0' * 64
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                owner.verify_partition(rows, self.ledger, self.assigned())

    def test_partition_requires_unchanged_exact_ledger_conclusion(self):
        changed = copy.deepcopy(self.ledger)
        changed[0]['conclusion_hex'] = '4343'
        with self.assertRaisesRegex(ValueError, 'conclusion differs'):
            owner.verify_partition(self.rows(), changed, self.assigned())

    def test_real_seven_cohort_source_and_ledger_ownership(self):
        repo = Path(__file__).resolve().parents[2]
        design = json.loads((repo / 'verification/cloud/hol-after-242-reconstruction-design-v2.json').read_text())
        totals = {}
        for cohort in design['cohorts']:
            auditor = repo / cohort['export_ownership_producer']
            self.assertEqual(hashlib.sha256(auditor.read_bytes()).hexdigest(), cohort['export_ownership_producer_sha256'])
            ledger_path = repo / cohort['exact_export_ledger']
            self.assertEqual(hashlib.sha256(ledger_path.read_bytes()).hexdigest(), cohort['exact_export_ledger_sha256'])
            sources = {}
            for row in cohort['sources']:
                source = repo / row['source']
                self.assertEqual(hashlib.sha256(source.read_bytes()).hexdigest(), row['source_sha256'])
                sources[row['unit']] = source.read_text()
            ledger = json.loads(ledger_path.read_text())
            assigned = owner.assign_exports(auditor.read_text(), cohort['export_ownership_variable'], sources, ledger)
            owner.verify_partition(cohort['sources'], ledger, assigned)
            totals[cohort['cohort']] = len(assigned)
        self.assertEqual(list(totals.values()), [134, 166, 171, 21, 11, 3, 10])
        self.assertEqual(sum(totals.values()), 516)
        stage1 = design['cohorts'][-1]
        self.assertEqual(stage1['sources'][0]['unit'], 'Source_success_refinement')
        self.assertTrue(all('.' not in name for name in stage1['sources'][0]['exact_export_names']))
        self.assertEqual(len(stage1['sources'][0]['exact_export_names']), 10)


if __name__ == '__main__':
    unittest.main()
