"""Source-only projection and synthetic receipt checks. No proof jobs."""
from contextlib import redirect_stderr
import gzip
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r
import hol_knot_irun_schedule as driver


class Projection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.earlier = r.c.preview_prefix(715)
        cls.plan,cls.files,cls.units,cls.opens,cls.control = r.recipe(cls.earlier)

    def test_digest_and_order(self):
        with patch.object(r.base,'predecessor',side_effect=AssertionError):
            preview = r.offline()
        for name,value in driver.static_preview().items():
            self.assertEqual(value,preview[name],name)
        self.assertEqual((preview['sources'],preview['exports'],preview['declarations']),(144,447,42))
        self.assertEqual((preview['source_bytes'],preview['staged_source_bytes']),(526328,526669))
        self.assertEqual(preview['expected_commands'],139)
        self.assertEqual(preview['expected_abbreviation_snapshots'],147)
        self.assertEqual(preview['bodies'],dict(new_definition=39,new_recursive_definition=3))
        self.assertFalse(preview['proof_acceptance'] or preview['full_port_complete']
                         or preview['component_replay_accepted'] or preview['predecessor_checked'])
        self.assertEqual(r.c.digest(self.files['knot-plan.json']),r.PLAN_SHA)
        files = self.files.copy()
        del files['knot-plan.json']
        self.assertEqual((self.plan,files,self.units,self.opens),driver.selection(self.earlier,{},715))
        self.assertEqual(self.control,driver.irun.continuation(self.plan,self.units))

    def test_scope_and_inputs(self):
        full,files,units,_,_ = r.retry.recipe(self.earlier)
        self.assertEqual(full['inputs'],self.plan['inputs'])
        self.assertEqual([x for x in units if x not in self.units],list(r.order.DEFERRED))
        self.assertEqual([x['order'] for x in self.plan['ordered_sources']],
                         [i for i in range(568,716) if i not in (603,604,606,612)])
        self.assertEqual([k for k in self.files if self.files[k] != files[k]],
                         [r.OBSERVER,'knot-plan.json'])
        self.assertEqual({k for k in files if k not in self.files},
                         {u.lower()+'.ml' for u in r.order.DEFERRED})
        dense = driver.execution_view(self.plan)
        self.assertEqual([e['order'] for e in dense['ordered_sources']],list(range(568,712)))
        self.assertEqual([e['order'] for e in dense['expected_inductive_bindings']],[568])
        self.assertEqual(self.plan['last'],715)
        with self.assertRaises(ValueError):
            driver.execution_view(dense)
        for item in ['expected_exact_exports','expected_exact_declaration_bindings','expected_inductive_bindings']:
            self.assertEqual(self.plan[item],[e for e in full[item] if e['unit'] not in r.order.DEFERRED])

    def test_semantic_edges(self):
        report = r.order.audit()
        self.assertEqual((report['source_files'],report['ordinary_heads'],report['inductive_heads']),(561,156,1))
        self.assertEqual(report['forward_references'],{603:r.order.OWNERS,612:r.order.OWNERS})
        self.assertEqual(report['deferred_orders'],[603,604,606,612])
        self.assertEqual(report['after_order'],1128)
        valid = [i for i in range(568,1129) if i not in r.DEFERRED]+list(r.DEFERRED)
        deps = {i:set() for i in valid}
        deps.update({603:{1128},604:{603},606:{604,605},612:{1128}})
        r.order.verify_schedule(valid,deps)
        for bad in (sorted(valid),valid[:-1],valid[:-2]+valid[-2:][::-1],valid[:-4]+[604,603,606,612]):
            with self.assertRaises(ValueError):
                r.order.verify_schedule(bad,deps)
        with patch.object(r.order,'OWNERS',{}),self.assertRaises(ValueError):
            r.order.audit()
        with patch.object(r,'DEFERRED',(603,604,612)),self.assertRaises(ValueError):
            r.recipe(self.earlier)

    def test_checked_coverage(self):
        r.check_summary(r.summary())
        for key,value in [('deferred_orders',[]),('deferred_orders',[603,604,606,612.0]),
                          ('contiguous_through',715),('contiguous_through',602.0),('source_changes',True),
                          ('staged_source_sha256',r.retry.SOURCE_SHA),('tactic_changes',[])]:
            with self.subTest(key=key),self.assertRaises(ValueError):
                r.check_summary({**r.summary(),key:value})
        for path in r.ADDED:
            with patch.dict(r.ADDED,{path:'0'*64}),self.assertRaises(ValueError):
                r.checker_pins()
        for argv in (['--version','2'],['--version','4'],['--last','711']):
            with self.subTest(argv=argv),redirect_stderr(io.StringIO()),self.assertRaises(SystemExit):
                r.main(argv)

    def test_synthetic_exit_and_counts(self):
        prev = r.base.prior_checker()
        monitor = r.checker_pins()
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            build = root/r.BUILD.name
            build.mkdir()
            for name,data in self.files.items():
                (build/name).write_bytes(data)
            earlier = ['u'+str(i) for i in range(1019)]
            prior = dict(stage3_review_sha256='original',baseline_units=earlier[:428],loaded_units=earlier[428:])
            common = dict(prev.PRIOR_ORIGINS,knot355_result_sha256=prev.RESULT355,knot355_review_sha256=prev.REV355,
                          knot567_result_sha256=r.base.RESULT567,knot567_review_sha256=r.base.REV567,
                          first=568,last=715,audit_sha256='audit',proof_acceptance=False,full_port_complete=False)
            checked = dict(common,**r.summary(),sources=144,registered_units=1165,result_sha256='result',
                           plan_sha256=r.PLAN_SHA,audit_reproduced=True)
            jobs = [('marker'+str(i),[],set()) for i in range(139)]
            inputs = dict.fromkeys(range(6643))
            result = dict(common,status='knot_mathematical_replay_passed_pending_review',
                          commands=[dict(label=k,command=[],outputs={},runner_sha256=r.base.PARALLEL_SHA)
                                    for k,_,_ in jobs],inputs=inputs,baseline_units=earlier[:428],
                          stage3_review_sha256='original',loaded_units=earlier[428:]+self.units)
            audit = dict.fromkeys(['exports','declarations','renamings','witnesses','registrations',
                                    'abbreviations','proof_acceptance','full_port_complete','ordinary_registrations',
                                    'auxiliary_witnesses','combined_registrations'],False)
            status = dict(wait_status=0,exit_code=0,signal=None,result_sha256='result')
            def check(view):
                with patch.object(prev,'read',side_effect=[view,result,audit]):
                    return r.verify_evidence(prev,monitor,prior,earlier,self.plan,self.files,self.units,jobs,inputs.copy())
            with patch.object(r,'BUILD',build),patch.object(r,'CLOUD',root), \
                 patch.object(r,'HERE',root/'evidence'/build.name),patch.object(monitor,'verify',return_value=status) as verify, \
                 patch.object(prev,'receipts',return_value='runtime.log') as receipts:
                self.assertEqual(check(checked),(checked,result,audit,'runtime.log'))
                receipts.assert_called_once_with(build,result,checked,139)
                verify.assert_called_once_with([sys.executable,'-B','-u','verification/cloud/hol_knot_irun_schedule.py',
                    '--build',str(build),*prev.THROUGH,'--through355',str(prev.PRIOR),prev.RESULT355,
                    '--through567',str(r.base.PRIOR),r.base.RESULT567,'--review-sha256',r.base.REV567,
                    '--last','715','--execute'])
                for bad in (dict(sources=148),dict(registered_units=1169),dict(deferred_orders=[]),
                            dict(plan_sha256=r.c.PLAN_SHA),dict(contiguous_through=715)):
                    with self.assertRaises(ValueError):
                        check({**checked,**bad})
                (build/r.retry.NAME).write_bytes(b'changed')
                with self.assertRaisesRegex(ValueError,'wrong staged file'):
                    check(checked)
                receipts.assert_called_once()

    def test_exact_input_comparison(self):
        # Only Git evidence is read. The prior requests describe paths in
        # production builds but none of those paths is opened by this test.
        old = r.base.PRIOR
        frozen = r.retry.pinned(r.base.FOLDER/'request.gz',
                          '38d0c25473201e001c8fc57555f4476422951c551ba4487c802b9ad58e3ec467')
        inputs = json.loads(gzip.decompress(frozen))['inputs']
        trial = r.retry.baseline()
        path, = [p for p in trial['inputs'] if p.startswith(str(old)+'/evidence/') and p.endswith('/command.log')]
        def inherited(k):
            return Path(k).parent == old and Path(k).name != r.base.ext.BOOT.replace('.ml','.cmo') and k.endswith('.cmo')
        loaded = sorted([Path(k).stem for k in inputs if inherited(k)],
                        key=lambda stem: str(old/(stem+'.cmo')) in trial['inputs'])
        self.assertEqual(len(loaded),591)
        self.assertEqual(sum(str(old/(stem+'.cmo')) in trial['inputs'] for stem in loaded),214)
        prior = dict(inputs=inputs,loaded_units=loaded,audit_sha256=trial['inputs'][str(old/'knot-audit.json')])
        plan, files, units = self.plan,self.files,self.units
        # The bootstrap is made of the previous live bytes and the new control
        # fragment. Substitute only a synthetic value in this offline inventory test.
        prev = r.base.prior_checker()
        expected = r.base.inventory(prev,prior,Path(path),trial['inputs'][path],r.BUILD,
                                    plan,files,r.retry.OLD_DRIVER)
        bootstrap = r.base.ext.BOOT
        expected[str(r.BUILD/bootstrap)] = 'synthetic bootstrap'
        generated = {str(r.BUILD/(u.lower()+ext)) for u in units+[Path(bootstrap).stem]
                     for ext in ('.cmi','.cmo')} | {str(r.BUILD/'stage2-baseline.byte')}
        runtime = [t.replace(str(r.retry.ORIGINAL),str(r.BUILD)) for t in trial['command']]
        jobs = [('generated',[],generated)]+[('stub',[],set())]*137+[('ocamlrun',runtime,set())]
        extended = r.inventory(expected,jobs)
        self.assertEqual(len(extended)+len(generated),6643)
        self.assertEqual(extended[str(r.BUILD/r.retry.NAME)],r.retry.STAGED_SHA)
        self.assertEqual(extended[str(r.CLOUD.parents[1]/'hol-light'/r.retry.NAME)],r.retry.SOURCE_SHA)
        self.assertEqual(extended[str(r.base.DRIVER)],r.retry.OLD_DRIVER)
        self.assertEqual({path:extended[str(path)] for path in r.retry.EXTRA},r.retry.EXTRA)
        self.assertEqual({path:extended[str(path)] for path in r.ADDED},r.ADDED)
        for unit in r.order.DEFERRED:
            name = unit.lower()+'.ml'
            self.assertIn(str(r.CLOUD.parents[1]/'hol-light'/name),extended)
            self.assertNotIn(str(r.BUILD/name),extended)
        for item in (r.BUILD/r.retry.NAME,r.BUILD/'knot-plan.json',r.base.DRIVER,r.base.MONITOR):
            bad = dict(expected)
            bad[str(item)] = '0'*64
            with self.subTest(item=item),self.assertRaises(ValueError):
                r.inventory(bad,jobs)
        for bad in (jobs[:-1],jobs[:-1]+[('ocamlrun',trial['command'],set())],
                    [jobs[0],jobs[0],*jobs[2:]]):
            with self.assertRaises(ValueError):
                r.inventory(expected,bad)


if __name__ == '__main__':
    unittest.main()
