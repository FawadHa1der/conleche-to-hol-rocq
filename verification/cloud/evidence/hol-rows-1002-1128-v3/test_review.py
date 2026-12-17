"""The schedule and sources are checked without consulting any proof directory."""
import copy
import unittest
from unittest.mock import patch

import history_review as h


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = h.preview_prefix()
        cls.rows = h.decoder.archive()
        cls.plan, files, cls.units, cls.opens, cls.control = h.recipe(cls.prior)
        cls.files = {u.lower()+'.ml':files[u.lower()+'.ml'] for u in cls.opens}

    def test_coverage(self):
        ids = {r['unit']:r['order'] for r in self.rows}
        prefix = [ids[k] for k in self.prior if k in ids]
        after = [ids[k] for k in self.units if k in ids]
        self.assertEqual(prefix,[i for i in range(1,1002) if i not in (603,604,606,612)])
        self.assertEqual(after,list(range(1002,1129))+[603,604,606,612])
        self.assertEqual(sorted(prefix+after),list(range(1,1129)))
        self.assertEqual(self.units[-6:],list(h.history.DEFERRED)+[h.AUDITOR,h.TERMINAL])
        self.assertEqual(len(self.files),131)

    def test_offline_preview(self):
        preview = h.source_fixture()
        self.assertEqual(preview['expected_commands'],124)
        self.assertEqual(preview['expected_abbreviation_snapshots'],134)
        self.assertEqual(preview['plan_inputs'],860)
        self.assertEqual(preview['source_bytes'],561078)
        self.assertEqual((preview['exports'],preview['declarations']),(261,16))
        self.assertEqual(preview['bodies'],dict(new_definition=14,new_recursive_definition=2))
        self.assertEqual(h.after_counts(self.plan),(3,2715,34,83,2875))
        self.assertEqual(preview['restored_orders'],[603,604,606,612])
        self.assertEqual(preview['deferred_orders'],[])
        self.assertEqual(preview['contiguous_through'],1128)
        self.assertTrue(preview['source_only'] and preview['preview_only'])
        for key in ('component_replay_accepted','predecessor_checked','proof_acceptance','full_port_complete'):
            self.assertIs(preview[key],False)

    def test_registry_rejects_missing_or_extra(self):
        for alteration in (self.prior[1:],self.prior[:-2],self.prior[::-1],
                           [self.prior[1],self.prior[0],*self.prior[2:]],
                           ['Source_generated_recursor_history',*self.prior],
                           ['Source_fire_runtime_levels',*self.prior],
                           [self.prior[0].lower(),*self.prior]):
            with self.assertRaises(ValueError):
                h.prerequisites(alteration,self.rows)

    def test_compiler_requirements(self):
        with self.assertRaisesRegex(ValueError,'compiler dependency'):
            h.prerequisites([x for x in self.prior if x!='Con_leche'],self.rows)
        rows = list(self.rows)
        rows[1001] = dict(rows[1001],dependency_units=['Source_generated_recursor_history'])
        with self.assertRaisesRegex(ValueError,'compiler dependency'):
            h.prerequisites(self.prior,rows)

    def test_delayed_provider(self):
        with patch.dict(h.history.OWNERS,{'source_fittedGraphKit':1129}):
            with self.assertRaisesRegex(ValueError,'quoted declaration'):
                h.prerequisites(self.prior,self.rows)
            with self.assertRaisesRegex(ValueError,'later declarations'):
                h.history.audit()

    def test_source_roster_and_bytes(self):
        files = dict(self.files)
        leaf = 'source_generated_recursor_history.ml'
        del files[leaf]
        with self.assertRaisesRegex(ValueError,'staged roster'):
            h.source_review(self.plan,files)
        for name in (leaf,'source_container_generated_history.ml','source_fitted_graph_contract.ml'):
            with self.subTest(name=name),self.assertRaisesRegex(ValueError,'staged bytes'):
                h.source_review(self.plan,{**self.files,name:self.files[name]+b' '})

    def test_different_inputs(self):
        plan = copy.deepcopy(self.plan)
        plan['inputs'].pop(next(iter(plan['inputs'])))
        with self.assertRaisesRegex(ValueError,'input roster'):
            h.source_review(plan,self.files)
        with self.assertRaisesRegex(ValueError,'original source inventory'):
            h.project(self.plan)

    def test_reject_renumbering_or_reordered_rows(self):
        dense = [dict(row,order=n) for n,row in enumerate(self.plan['ordered_sources'],998)]
        for bad in (dict(first=998),dict(contiguous_through=1001),dict(restored_orders=[]),
                    dict(deferred_orders=[603]),dict(ordered_sources=dense),
                    dict(ordered_sources=sorted(self.plan['ordered_sources'],key=lambda x:x['order']))):
            with self.assertRaisesRegex(ValueError,'schedule'):
                h.source_review(dict(self.plan,**bad),self.files)

    def test_propositions_and_declarations(self):
        for key,reason in [('expected_exact_exports','theorem statements'),
                           ('expected_exact_declaration_bindings','definition bodies')]:
            plan = copy.deepcopy(self.plan)
            row = plan[key][-1]
            row['quotation'] += ' '
            row['quotation_sha256'] = h.digest(row['quotation'].encode())
            with self.assertRaisesRegex(ValueError,reason):
                h.source_review(plan,self.files)
        plan = copy.deepcopy(self.plan)
        plan['expected_exact_declaration_bindings'].reverse()
        with self.assertRaisesRegex(ValueError,'registration order'):
            h.source_review(plan,self.files)

    def test_recursive_coverage(self):
        with patch.object(h,'RECURSIVE',h.RECURSIVE[::-1]),self.assertRaisesRegex(ValueError,'definition bodies'):
            h.source_review(self.plan,self.files)
        self.assertEqual([d['head'] for d in self.plan['expected_exact_declaration_bindings'][-5:]],
                         ['source_containerGeneratedHistory','source_containerRecursorHistoryState',
                          'source_containerHistoryState','source_containerAvailableHistoryState',
                          'source_generatedRecursorHistory'])

    def test_visibility_and_export_arrays(self):
        p = copy.deepcopy(self.plan)
        vis = p['interface_plan']['source_visibility_candidates']
        with self.assertRaisesRegex(ValueError,'compiler open'):
            next(v for v in vis.values() if v['bindings'])['bindings'][0]['provider'] = 'Missing'
            h.source_review(p,self.files)
        p = copy.deepcopy(self.plan)
        p['ordered_sources'][-1]['original_export_arrays'][0]['textual_name_value_identity'] = False
        with self.assertRaisesRegex(ValueError,'provenance'):
            h.source_review(p,self.files)

    def test_observer_and_continuation(self):
        self.assertEqual(h.digest(h.observer(self.plan)),h.OBSERVER_SHA)
        self.assertEqual(h.digest(self.control),h.CONTINUATION_SHA)
        self.assertEqual(self.control.count(b'HISTORY_REGISTER'),1)
        self.assertIn(b'emit_state "HISTORY"',self.control)
        self.assertIn(b'checked_abbrevs "BEFORE"',self.control)
        self.assertLess(self.control.index(b'observe_relations name;'),self.control.index(b'checked_abbrevs name;'))
        with self.assertRaisesRegex(ValueError,'initializer order'):
            h.continuation(self.units[::-1])


if __name__ == '__main__':
    unittest.main()
