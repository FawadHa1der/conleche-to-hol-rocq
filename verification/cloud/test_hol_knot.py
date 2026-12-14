"""Regression checks for rows 65–110 without running HOL."""
import hashlib
import json
import re
import unittest
from unittest.mock import patch

import hol_knot_sources as sources
import replay_hol_knot as replay


class Knot(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads(sources.PLAN.read_bytes())['ordered_units']
        # Synthetic registry for the selector. Actual replay uses the authenticated prior state.
        cls.prior = {r['unit'] for r in cls.rows[:64]}
        needed = {u for r in cls.rows[64:110] for u in r['dependency_units']}
        cls.prior.update(needed - {r['unit'] for r in cls.rows})
        cls.plan = sources.select(65, 110, cls.prior)

    def test_registration_counts_and_opens(self):
        self.assertEqual(len(self.plan['ordered_sources']), 46)
        self.assertEqual(len(self.plan['expected_exact_exports']), 288)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 102)
        self.assertEqual(len(self.plan['expected_type_witnesses']), 8)
        self.assertFalse(self.plan['proof_acceptance'])
        uses = {row['order'] for row in self.rows[64:110] if re.search(
            rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC|LT_SUC_REFL)\b',
            sources.local(row['host_source']).read_bytes())}
        self.assertEqual(uses, replay.ARITH_ROWS)

    def test_historical_quotations(self):
        changed = []
        for row in self.rows[64:110]:
            unit = row['unit']
            data = original = sources.local(row['host_source']).read_bytes()
            for current, old, _ in sources.SOURCE_EDITS.get(unit, (None, []))[1]:
                original = original.replace(current, old)
            self.assertEqual(hashlib.sha256(original).hexdigest(), row['host_source_sha256'])
            exports, decl, types = sources.bindings(row, *sources.source_text(data, unit))
            first, previous, original_types = sources.bindings(row, *sources.source_text(original, unit))
            self.assertEqual(exports, first)
            self.assertEqual(types, original_types)
            changed.extend(a['name'] for a, b in zip(decl, previous, strict=True) if a != b)
        self.assertEqual(changed, ['Source_abstract_range.SOURCE_ABSTRACT_RANGE'])

    def test_recursive_head_requires_the_exact_shared_type(self):
        ty = ('con', 'num', ())
        head, closed = ('free', 'f', ty), ('c', 'f', ty)
        self.assertEqual(replay.recursive_body((head, head), 'f', ty), (closed, closed))
        for tree in [(), closed, (head, closed), (head, ('free', 'f', ('var', 'x'))),
                     (head, ('free', 'g', ty))]:
            with self.subTest(tree=tree), self.assertRaises(ValueError):
                replay.recursive_body(tree, 'f', ty)

    def test_wrong_parenthesis_reversal(self):
        unit = 'Source_abstract_range'
        digest, edits = sources.SOURCE_EDITS[unit]
        with patch.dict(sources.SOURCE_EDITS, {unit: (digest, edits[1:])}):
            with self.assertRaisesRegex(ValueError, 'wrong historical source'):
                sources.select(65, 72, self.prior)

    def test_incomplete_worker_proof_reversal(self):
        unit = 'Source_indexed_worker_twins'
        digest, edits = sources.SOURCE_EDITS[unit]
        with patch.dict(sources.SOURCE_EDITS, {unit: (digest, edits[1:])}):
            with self.assertRaisesRegex(ValueError, 'wrong historical source'):
                sources.select(65, 75, self.prior)

    def test_incomplete_prefix(self):
        with self.assertRaisesRegex(ValueError, 'exact preceding knot prefix'):
            sources.select(65, 110, self.prior - {self.rows[63]['unit']})

    def test_missing_provider(self):
        with self.assertRaisesRegex(ValueError, 'missing prerequisite'):
            sources.select(65, 110, self.prior - {'Hol_fast'})


if __name__ == '__main__':
    unittest.main()
