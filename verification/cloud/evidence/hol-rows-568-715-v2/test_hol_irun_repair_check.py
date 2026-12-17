"""Tests using only the source catalogue, local candidate bytes and deliberate corruptions."""
import copy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
sys.path.insert(0, str(CLOUD/'evidence'/'hol-rows-568-715-v1'))
sys.path.insert(0, str(CLOUD))
sys.path.insert(0, str(HERE))
import hol_irun_repair_check as check
import irun_review


class Repair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = (CLOUD.parents[1]/'hol-light'/check.FILE).read_bytes()
        cls.staged = (HERE/check.FILE).read_bytes()
        cls.plan = irun_review.recipe(irun_review.preview_prefix(568), 568)[0]

    def test_whole_plan_and_focus(self):
        for plan in (self.plan, irun_review.recipe(irun_review.preview_prefix(715), 715)[0]):
            result = check.inspect(self.original, self.staged, plan)
            self.assertEqual(result['changed_proofs'], [check.NAMES[i] for i in (0, 1, 3)])
            self.assertEqual(result['statements_changed'], 0)
            self.assertEqual(len(result['quotation_sha256']), 5)
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])

    def test_byte_pins(self):
        for left, right in ((self.original+b' ', self.staged), (self.original, self.staged+b' '),
                            (self.original, self.original), (self.staged, self.original)):
            with self.assertRaisesRegex(ValueError, 'bytes'):
                check.inspect(left, right, self.plan)

    def test_independent_checks_even_with_new_stage_pin(self):
        edits = [(b'ds fe mid out fuel.', b'ds fe mid out other.', 'relation'),
                 (b'out=fe', b'fe=out', 'propositions'),
                 (b'",SOURCE_FUELED_RUN_CONS', b'",SOURCE_FUELED_RUN_NIL', 'array'),
                 (b'GEN_REWRITE_TAC LAND_CONV', b'GEN_REWRITE_TAC RAND_CONV', 'unapproved tactic'),
                 (b'[APPEND;', b'[APPEND_NIL;', 'unapproved tactic'),
                 (b'if hyp th<>[]', b'if false', 'outside'),
                 (b'open Con_leche;;', b'open Con_leche;;\nlet () = ();;', 'outside')]
        for before, after, reason in edits:
            bad = self.staged.replace(before, after, 1)
            self.assertNotEqual(bad, self.staged)
            with self.subTest(reason=reason), patch.object(check, 'STAGED', check.digest(bad)), \
                 self.assertRaisesRegex(ValueError, reason):
                check.inspect(self.original, bad, self.plan)

    def test_plan_preserves_historical_bindings(self):
        for key in ('source', 'witnesses', 'exports', 'array', 'declarations', 'inputs', 'other'):
            p = copy.deepcopy(self.plan)
            row = p['ordered_sources'][0]
            if key == 'source':
                row['source']['sha256'] = check.STAGED
            elif key == 'witnesses':
                p['expected_inductive_bindings'][0]['witnesses'].reverse()
            elif key == 'exports':
                p['expected_exact_exports'][0]['quotation'] += ' '
            elif key == 'array':
                row['original_export_arrays'][0]['named_exports'].reverse()
            elif key == 'declarations':
                row['declaration_bindings'].append('x')
            elif key == 'inputs':
                p['inputs']['/another/hol-light/'+check.FILE] = check.STAGED
            else:
                p['extra'] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                check.inspect(self.original, self.staged, p)


if __name__ == '__main__':
    unittest.main()
