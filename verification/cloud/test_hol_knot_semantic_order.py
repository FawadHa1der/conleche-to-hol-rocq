"""Offline regressions. Run this file with python3 -B from the repository root."""
import unittest

import hol_knot_semantic_order as order
import hol_knot_inductive_sources as sources


class SemanticOrderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = order.root({})['ordered_units']
        names = {r['unit'] for r in cls.rows}
        cls.extra = sorted({u for r in cls.rows[602:1128] for u in r['dependency_units']} - names)
        cls.canonical = sources.select(603,1128,cls.prior(603),{})
        sources.source_bindings(order.src.ROOT / 'hol-light', cls.canonical)

    @classmethod
    def prior(cls, first):
        return [cls.rows[i-1]['unit'] for i in order.schedule(1,first-1)] + cls.extra

    def view(self, start, end):
        return order.select_window(start, end, self.prior(start), self.canonical, {})

    def test_report(self):
        pins = {}
        report = order.inspect(pins)
        self.assertEqual(order.hash_json(report),order.REPORT)
        self.assertEqual(len(pins),1759)
        self.assertEqual((report['compiler_edges'],report['combined_edges']),(5581,7639))
        self.assertEqual(report['registration_conflicts'],{'source_indexBuild':[74,1364]})
        self.assertEqual(report['affected_late_uses'],[1364,1366])
        self.assertEqual(report['forward_references'],{'603':order.FUTURE,'612':order.FUTURE})
        self.assertEqual(report['delayed'],[603,604,606,612])
        self.assertFalse(report['full_port_complete'])
        self.assertFalse(report['proof_acceptance'])
        self.assertEqual(report['registry_credit'],0)

    def test_stable_kahn(self):
        self.assertEqual(order.topological({1:set(), 2:{4}, 3:{1}, 4:set(), 5:set()}),[1,3,4,2,5])
        for graph in ({1:{2},2:{1}}, {1:{2}}, {2:set()}, {1:{1}}):
            with self.assertRaises(ValueError):
                order.topological(graph)

    def test_permutation(self):
        before, after = order.schedule(1,602),order.schedule(1129,1417)
        self.assertEqual(before,list(range(1,603)))
        self.assertEqual(after,list(range(1129,1418)))
        self.assertEqual(order.schedule(603,609),[605,607,608,609,610,611,613])
        self.assertEqual(order.schedule(1123,1129),[1127,1128,603,604,606,612,1129])
        self.assertEqual(sorted(order.schedule(1,1417)),list(range(1,1418)))
        for a,b in ((1,1418),(0,1),(2,1),(True,2),(1,1.0)):
            with self.assertRaises(ValueError):
                order.schedule(a,b)

    def test_exact_windows(self):
        views = []
        for a,b,exports,decls,prefix in ((603,711,326,17,602),(712,997,776,98,602),
                                        (998,1128,261,16,1128),(712,1128,1037,114,1128),
                                        (603,1128,1363,131,1128)):
            p = self.view(a,b)
            self.assertEqual([r['order']for r in p['ordered_sources']], order.schedule(a,b))
            self.assertEqual(len(p['ordered_sources']),b-a+1)
            self.assertEqual(p['contiguous_through'],prefix)
            self.assertEqual(len(p['expected_exact_exports']),exports)
            self.assertEqual(len(p['expected_exact_declaration_bindings']),decls)
            self.assertEqual(p['deferred_orders'],list(order.DELAY) if b<1128 else [])
            sources.check_plan(order.execution_view(p))
            views.append(p)
        for key in ('ordered_sources','expected_exact_exports','expected_exact_declaration_bindings'):
            self.assertEqual(sum((v[key] for v in views[:3]),[]),views[-1][key])
            canonical = {r.get('name',r['unit']):r for r in self.canonical[key]}
            self.assertEqual({r.get('name',r['unit']):r for r in views[-1][key]}, canonical)

    def test_prior_is_actual(self):
        prior = self.prior(712)
        for bad in (prior[1:],prior+[prior[-1]],prior+[self.rows[602]['unit']],
                    prior[:9]+prior[9:11][::-1]+prior[11:],
                    [u for u in prior if u!='Hol_fast']):
            with self.assertRaises(ValueError):
                order.select_window(712,1128,bad,self.canonical,{})

    def test_canonical_pins(self):
        for field in ('ordered_sources','expected_exact_exports','expected_exact_declaration_bindings'):
            corrupted = dict(self.canonical)
            corrupted[field] = self.canonical[field][1:]
            with self.assertRaises(ValueError):
                order.select_window(712,1128,self.prior(712),corrupted,{})
        with self.assertRaises(ValueError):
            order.select_window(712,1128,self.prior(712),self.canonical,
                                {str(order.src.PLAN):'0'*64})

    def test_declarations_reject_changed_controls(self):
        for i, expr in ((712,'let x = new_axiom \x60F\x60;;'),
                        (715,'new_type_abbrev("a",\x60:num\x60);;'),
                        (1368,'let x=1;;'),(1393,'let x=2;;')):
            with self.assertRaises(ValueError):
                order.declarations(i,expr,order.src.LITERAL.sub(' ',expr))

    def test_distinguish_execution(self):
        window = self.view(712,997)
        with self.assertRaises(ValueError):
            sources.check_plan(window)
        changed = dict(window, ordered_sources=window['ordered_sources'][::-1])
        with self.assertRaises(ValueError):
            order.execution_view(changed)
        dense = order.execution_view(window)
        self.assertEqual(dense['ordered_sources'][0]['order'],712)
        self.assertEqual(window['ordered_sources'][0]['order'],716)

    def test_partial_completion(self):
        for i,remaining,prefix in ((1124,[603,604,606,612],602),(1125,[604,606,612],603),
                                   (1126,[606,612],605),(1127,[612],611),(1128,[],1128)):
            win = self.view(712,i)
            self.assertEqual(win['deferred_orders'],remaining)
            self.assertEqual(win['contiguous_through'],prefix)


if __name__ == '__main__':
    unittest.main()
