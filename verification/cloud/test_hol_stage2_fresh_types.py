"""Regression tests for parser-invented HOL type variable names."""
import unittest
from unittest.mock import patch

import hol_stage2_fresh_types as fresh


class GeneratedTypes(unittest.TestCase):
    def setUp(self):
        self.src = '?17'
        self.dst = '?81'
        self.ty = ('var', self.src)
        self.tree = ('l', self.ty, ('a', ('c', '?17', ('con', 'fun', (self.ty, ('var', 'A')))),
                                    ('bound', 0, self.ty)))
        self.renamed = ('l', ('var', self.dst),
                        ('a', ('c', '?17', ('con', 'fun', (('var', self.dst), ('var', 'A')))),
                         ('bound', 0, ('var', self.dst))))

    def test_only_type_nodes_change(self):
        self.assertEqual(fresh.rename(self.tree, self.src, self.dst), self.renamed)
        self.assertEqual(fresh.rename(self.renamed, self.dst, self.src), self.tree)

    def test_reject_merged_variables(self):
        for v in (self.dst, '?345'):
            with self.assertRaises(ValueError):
                fresh.rename(('con', 'fun', (self.ty, ('var', v))), self.src, self.dst)

    def test_reject_specialization_or_fixed_type(self):
        for old, new in [('A', self.dst), (self.src, 'num'), (self.src, 'A'), ('?1', '?1'),
                         (self.src, '?'), ('?33', self.dst), (self.src, '?2a')]:
            with self.subTest(old=old, new=new), self.assertRaises(ValueError):
                fresh.rename(self.tree, old, new)

    def test_bind_single_shared_head(self):
        v = ('free', 'f', self.ty)
        c = ('c', 'f', self.ty)
        def bind(tree, schema=('var', '?81')):
            return fresh.bind_head(tree, 'f', schema, self.src, self.dst)
        self.assertEqual(bind((v, v, v)), (c, c, c))
        for bad in [(v, v), (v, v, v, c), (v, v, ('free', 'g', self.ty)),
                    (v, v, ('free', 'f', ('var', '?24')))]:
            with self.assertRaises(ValueError):
                bind(bad)
        with self.assertRaises(ValueError):
            bind((v, v, v), ('con', 'num', ()))

    @patch.object(fresh, 'RECURSIVE', {})
    def test_missing_duplicate_and_mismatched_evidence(self):
        names = sorted(fresh.ELIGIBLE)
        report = {'exports': [dict(name=n, expected={'hex': 'expect'}, actual={'hex': 'thm'})
                              for n in names], 'declarations': []}
        rows = ['\t'.join([fresh.MARKER, n, self.src, self.dst, 'raw']) for n in names]
        terms = {'raw': self.tree, 'expect': self.renamed, 'thm': self.renamed}
        # Isolate record pairing from the legacy term decoder.
        with patch.object(fresh, 'validate_full_state', return_value={'types': {}, 'constants': {}}), \
             patch.object(fresh, '_term', side_effect=lambda key, *_: {'alpha': terms[key]}):
            def check(lines):
                return fresh.check_fresh_types('\n'.join(lines), [], report)
            self.assertEqual(set(check(rows)), fresh.ELIGIBLE)
            for bad in [rows[:-1], rows + rows[:1], rows + [rows[0].replace(names[0], 'other')]]:
                with self.assertRaises(ValueError):
                    check(bad)
            for changed in [('con', 'num', ()), ('var', 'B'), ('bound', 1, ('var', self.dst))]:
                terms['thm'] = ('l', changed, self.renamed[2])
                with self.assertRaises(ValueError):
                    check(rows)
