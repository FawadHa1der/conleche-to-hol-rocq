"""Offline tests using only pinned sources and synthetic records."""
from io import BytesIO
from pathlib import Path
from types import SimpleNamespace
import hashlib
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_history_retry as run
import hol_history_retry_exit as monitor

previous, history, common = run.previous, run.history, run.common
EARLIER = (*previous.base.nat.EARLIER, previous.base.nat.RESULT286, previous.previous.previous.RESULT355,
           previous.previous.RESULT567)
PINS = ('a'*64, 'b'*64, 'c'*64, 'd'*64)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def temp(test):
    parent = Path(__file__).resolve().parent
    folder = tempfile.TemporaryDirectory(dir=None if parent == run.CLOUD else parent)
    test.addCleanup(folder.cleanup)
    return Path(folder.name)


def fixture_prior():
    rows = previous.catalogue()
    extras = {u for r in rows[602:1128] for u in r['dependency_units']} - {r['unit'] for r in rows}
    return ([r['unit'] for r in rows[:1001] if r['order'] not in (603,604,606,612)]
            + sorted(extras) + [run.decoder.AUDITOR,run.decoder.TERMINAL])


def templates():
    def compile_job(name, pp):
        args = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name, command=['ocamlc',*args,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90, outputs=[])
    def fixed(name):
        return dict(label=name, command=[name], seconds=2400 if name=='ocamlrun' else 90, outputs=[])
    return [fixed('boot'), compile_job(run.decoder.AUDITOR,True),compile_job(run.decoder.TERMINAL,False),
            fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = fixture_prior()
        cls.pins = {}
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.prior,cls.pins)

    def test_source_preview(self):
        with patch.object(previous,'prepare',side_effect=AssertionError), \
             patch.object(run.current,'execute',side_effect=AssertionError):
            preview = run.static_preview()
        self.assertEqual([preview[k] for k in ('sources','units','exports','declarations')],[131,133,261,16])
        self.assertEqual(preview['restored_orders'],[603,604,606,612])
        self.assertEqual(preview['deferred_orders'],[])
        self.assertEqual(preview['contiguous_through'],1128)
        self.assertEqual(preview['plan_sha256'],history.PLAN)
        self.assertEqual(preview['observer_sha256'],history.OBSERVER)
        self.assertEqual(preview['continuation_sha256'],history.CONTINUATION)
        self.assertTrue(preview['source_only'] and preview['preview_only'])
        self.assertFalse(preview['predecessor_checked'] or preview['proof_acceptance'] or preview['full_port_complete'])
        for bad in (1127,1129,1128.0,False):
            with self.assertRaises(ValueError):
                run.static_preview(bad)

    def test_pinned_inputs(self):
        self.assertEqual(len(self.plan['inputs']),860)
        self.assertEqual(sum(len(self.files[name.lower()+'.ml']) for name in self.opens),561078)
        for path,pin in {**run.CHECKERS,**run.decoder_pin()}.items():
            self.assertEqual(self.pins[str(path)],pin)
            self.assertEqual(sha(path.read_bytes()),pin)
        for path,pin in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],pin)
        with patch.object(previous,'REV715',None), patch.object(previous,'RESULT715','a'*64):
            with self.assertRaises(ValueError):
                run.decoder_pin()

    def test_decoder_checks_retained(self):
        self.assertEqual(previous.base.OBSERVER,previous.fresh.BEFORE)
        self.assertEqual(previous.OBSERVER,previous.fresh.AFTER)
        for path in (previous.__file__,previous.base.__file__,previous.fresh.__file__,
                     run.hol_decoder_retry_exit.__file__):
            self.assertEqual(self.pins[path],sha(Path(path).read_bytes()))
        for path in run.CHECKERS:
            if 'decoder' in str(path) or '716-1001' in str(path):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    run.controls({str(path):'1'*64})

    def test_slot_view_never_replaces_source(self):
        dense = history.execution_view(self.plan)
        self.assertEqual([r['order'] for r in dense['ordered_sources']],list(range(998,1129)))
        expected = list(range(1002,1129))+[603,604,606,612]
        self.assertEqual([r['order'] for r in self.plan['ordered_sources']],expected)
        self.assertEqual(self.units[-6:-2],list(previous.DEFERRED))
        self.assertEqual(self.units[-7],'Source_fitted_graph_contract')
        self.assertEqual([d['name'] for d in self.plan['expected_exact_exports']],
                         [name for r in self.plan['ordered_sources'] for name in r['expected_exports']])
        for newer in (dense, dict(self.plan,ordered_sources=self.plan['ordered_sources'][:-1]),
                      dict(self.plan,restored_orders=[]),dict(self.plan,contiguous_through=602),
                      dict(self.plan,expected_exact_exports=self.plan['expected_exact_exports'][1:])):
            with self.assertRaises(ValueError):
                history.render(newer)

    def test_registry_rejects_wrong_prefix_and_restoration(self):
        history.registry(self.prior,self.plan,self.units)
        for bad in (self.prior[1:],self.prior[:-1],self.prior[:-2]+[previous.DEFERRED[0]]+self.prior[-2:]):
            with self.assertRaises(ValueError):
                history.registry(bad,self.plan,self.units)
        for indexes in ((126,127),(127,128),(129,130)):
            bad = self.units.copy()
            i,j = indexes
            bad[i],bad[j] = bad[j],bad[i]
            with self.assertRaises(ValueError):
                history.registry(self.prior,self.plan,bad)
            with self.assertRaises(ValueError):
                history.continuation(self.plan,bad)

    def test_staged_bytes_and_exact_bindings(self):
        stage = temp(self)
        for key,data in self.files.items():
            (stage/key).write_bytes(data)
        history.staged_bindings(stage,self.plan)
        name = 'source_container_generated_history.ml'
        (stage/name).write_bytes(self.files[name]+b'\n')
        with self.assertRaises(ValueError):
            history.staged_bindings(stage,self.plan)

    def test_schedule_similarity(self):
        template = templates()
        build = Path('/synthetic/target')
        jobs = common.schedule(build,template,self.units,self.opens,run.decoder,history)
        self.assertEqual(len(jobs),124)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(build/(name.lower()+ext)) for name in self.units for ext in ('.cmo','.cmi')])
        self.assertEqual(jobs[-3:],template[-3:])
        self.assertEqual(jobs[-5]['label'],'compile_'+history.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])
        with self.assertRaises(ValueError):
            common.schedule(build,template,self.units,dict(reversed(self.opens.items())),run.decoder,history)
        template[-1]['seconds'] = 1200
        with self.assertRaises(ValueError):
            common.schedule(build,template,self.units,self.opens,run.decoder,history)

    def test_history_heads_must_appear_only_in_new_state(self):
        new = {'constants':{n:True for n in (set(previous.DEFERRED_HEADS)|set(run.semantic.FUTURE))}}
        old = {'constants':{n:True for n,i in run.semantic.FUTURE.items() if i<=1001}}
        audit = dict(registrations=dict(new_types={}, new_constants=16, new_definitions=16),witnesses={})
        with patch.object(run.decoder,'_inherited') as inherited, \
             patch.object(run.irun.abbrevs,'audit',return_value=([],{'snapshots':134})), \
             patch.object(run.knot,'audit_records',return_value=audit):
            history.audit_records(old,new,self.plan,[],self.prior,self.units)
            self.assertEqual(inherited.call_count,2)
            for malformed in (old,new,{'constants':{}}):
                if malformed is new:
                    with self.assertRaises(ValueError):
                        history.audit_records(new,new,self.plan,[],self.prior,self.units)
                else:
                    with self.assertRaises(ValueError):
                        history.audit_records(old,malformed,self.plan,[],self.prior,self.units)


class Boundary(unittest.TestCase):
    prior = (b'CLOUD_BEGIN\nNAT_MULTI_PARSE\tname\nCLOUD_STAGE2_STATE_END\tNAT\nLFP_BEGIN\n'
             b'CLOUD_STAGE2_STATE_END\tLFP\nIRUN_BEGIN\nIRUN_WITNESS\trules\t0\t0\tff\n'
             b'CLOUD_STAGE2_STATE_END\tIRUN\nDECODER_BEGIN\nHABS_END\tBEFORE\t3\n'
             b'DECODER_END\nCLOUD_STAGE2_STATE_END\tDECODER\n')
    now = prior + b'HISTORY_BEGIN\nHISTORY_LOADING\tExample\nHISTORY_END\nCLOUD_STAGE2_STATE_END\tHISTORY\n'

    def test_adjacent_phases(self):
        def read(log):
            return common.snapshots(BytesIO(self.prior),BytesIO(log),run.STAGES,run.PROTOCOL)
        with patch.object(run.knot,'final_state',side_effect=lambda lines,phase:phase):
            self.assertEqual(read(self.now),('DECODER','HISTORY',[['HISTORY_LOADING','Example'],['HISTORY_END']]))
            for old,new in [(b'NAT_MULTI_PARSE',b'NAT_OTHER'),(b'LFP_BEGIN',b'bad'),(b'IRUN_WITNESS',b''),
                            (b'HABS_END',b'other'),(b'DECODER_END',b'bad'),(b'HISTORY_BEGIN',b'other'),
                            (b'HISTORY_BEGIN',b'x\nHISTORY_BEGIN'),(b'HISTORY_END',b'HISTORY_BEGIN'),
                            (b'HISTORY_END',b'Fatal error: abort'),(b'HISTORY_END',b'HISTORY_END\x00')]:
                with self.subTest(old=old,new=new),self.assertRaises(ValueError):
                    read(self.now.replace(old,new))
            for log in (self.now[:-1], self.now+b'garbage\n', self.now+b'HISTORY_END\n'):
                with self.assertRaises(ValueError):
                    read(log)

    def test_summary(self):
        with patch.object(run.current,'reconstruct',return_value={'commands':124}) as check:
            value=run.reconstruct(Path('/synthetic/target'),1128,run.prepare,{})
        check.assert_called_once_with(Path('/synthetic/target'),1002,1128,run.prepare,run.audit_run,{})
        self.assertEqual(value,dict(commands=124,**run.summary()))

    def test_monitor(self):
        argv=[sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1128','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_history_retry_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(28,'relative'),(33,'1127'),(34,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])

    def test_no_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through715','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class AuthenticatedTransfer(unittest.TestCase):
    def setUp(self):
        a,b,c,d = PINS
        self.enterContext(patch.multiple(previous.base,RESULT715=a,REV715=b))
        self.enterContext(patch.multiple(previous,RESULT715=a,REV715=b))
        self.enterContext(patch.multiple(run,RESULT1001=c,REV1001=d))
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate((*EARLIER,a,c))]
        self.old_lineage = previous.lineage(self.origins[:-1],b)

    def test_each_origin_and_review(self):
        self.assertEqual(run.lineage(self.origins,run.REV1001),
                         dict(self.old_lineage,knot1001_result_sha256=run.RESULT1001,
                              knot1001_review_sha256=run.REV1001))
        for i in range(len(self.origins)):
            malformed = self.origins.copy()
            malformed[i] = (malformed[i][0],'0'*64)
            with self.assertRaises(ValueError):
                run.lineage(malformed,run.REV1001)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'f'*64)

    def test_exact_review(self):
        same = dict(first=716,last=1001,commands=284,declarations=98,new_constants=98,
                    type_witnesses=0,inductive_relations=[],relation_witnesses=0,**previous.coverage(),
                    proof_acceptance=False,full_port_complete=False,plan_sha256=previous.PLAN1001,
                    result_sha256=run.RESULT1001,audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old_lineage,sources=286,registered_units=1453,exports=776,new_types={},
                     audit_reproduced=True,new_definitions=98,renamings=0)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=previous.REV715,
                      mathematical_prefix_before=943,mathematical_prefix_after=943,
                      mathematical_sources_before=1052,mathematical_sources_after=1338,
                      mathematical_sources_added=286,registered_units_before=1165,registered_units_after=1453,
                      closed_exports=776,bodies=dict(new_definition=91,new_recursive_definition=7),
                      new_type_operators=0,new_basic_definitions=98,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(IRUN=[3,2601,34,83,2761],DECODER=[3,2699,34,83,2859]),
                      generated_type_renamings=[],generated_type_maps={},checked_union_heads=['c_unionTagged','c_unionSet'],
                      source_changes=0,observer_sha256=previous.OBSERVER,
                      abbreviations=dict(snapshots=289,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        run.check_review(report,audit,self.origins)
        mapped = dict(report,generated_type_renamings=['A'],generated_type_maps={'A':{'?1':'?4','?3':'?7'}})
        summary = dict(audit,renamings=1)
        run.check_review(mapped,summary,self.origins)
        for malformed in [{}, {'A':{}}, {'A':{'?1':'?4','?3':'?4'}},{'A':{'?1':'?1'}},
                          {'A':{'A':'?1'}},{'A':{'?1':'V'}},{'B':{'?1':'?7'}}]:
            with self.subTest(table=malformed), self.assertRaises(ValueError):
                run.check_review(dict(mapped,generated_type_maps=malformed),summary,self.origins)
        for key,value in (('deferred_orders',[]),('deferred_orders',[603,604,606,612.0]),('type_witnesses',False),
                          ('source_changes',1),('preserved_axioms',4),('checked_union_heads',[]),
                          ('mathematical_prefix_after',1338),('observer_sha256','0'*64),('snapshots',{})):
            with self.subTest(key=key),self.assertRaises(ValueError):
                run.check_review(dict(report,**{key:value}),audit,self.origins)
        for key,value in (('knot715_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                          ('audit_reproduced',False),('commands',285),('contiguous_through',1001),
                          ('exports',775),('new_types',{'fake':1}),('result_sha256','0'*64)):
            with self.subTest(key=key),self.assertRaises(ValueError):
                run.check_review(report,dict(audit,**{key:value}),self.origins)

    def test_decoder_map_transfer(self):
        seen = dict(generated_type_renamings=['A','B'],generated_type_maps={
            'A':{'?10':'?8','?2':'?6','?7':'?9'}, 'B':{'?8':'?42'}})
        first = {'name':'A','from':'?10,?2,?7','to':'?8,?6,?9'}
        second = {'name':'B','from':'?8','to':'?42'}
        run.check_maps(seen,dict(renamings=[first,second]))
        for wrong in [[second,first],[first],[first,first,second],
                      [dict(first,to='?6,?8,?9'),second],[dict(first,to='?8,?6'),second],
                      [{'name':'A','from':'?2,?10,?7','to':'?6,?8,?9'},second]]:
            with self.subTest(wrong=wrong),self.assertRaises(ValueError):
                run.check_maps(seen,dict(renamings=wrong))

    def test_waitpid_inventory_join(self):
        tmp = temp(self)
        prior = tmp/'prior'
        evidence = tmp/'verification/cloud/evidence/prior'
        evidence.mkdir(parents=True)
        audit = dict(key='value')
        replay = json.dumps(audit).encode()
        saved = json.dumps(dict(command_inputs=1,bootstrap_sha256='b'*64,review_sha256=sha(replay))).encode()
        (evidence/'checked-replay.json').write_bytes(replay)
        (evidence/'component-review.json').write_bytes(saved)
        for name in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
            (evidence/name).write_bytes(b'fixture')
        a = self.origins[:-1]+[(prior,run.RESULT1001)]
        driver = tmp/'verification/cloud/decoder.py'
        module = SimpleNamespace(ROWS=previous.ROWS,__file__=str(driver))
        exit_record = dict(exit_code=0,wait_status=0,signal=None,result_sha256=run.RESULT1001)
        seen = []
        def verify(argv):
            seen.append(argv)
            return exit_record
        watchdog = SimpleNamespace(verify=verify,DRIVER='verification/cloud/decoder.py')
        result = dict(inputs={str(prior/common.ext.BOOT):'b'*64})
        def check():
            return common.review_inputs(prior,a,result,audit,module,1001,sha(saved),previous.REV715,watchdog,
                                        lambda record,audit,origins:None)
        with patch.object(common,'CLOUD',tmp/'verification/cloud'):
            self.assertEqual(len(check()),6)
            self.assertEqual(seen[0][-3:],['--last','1001','--execute'])
            (evidence/'terminal-tool-return.json').write_bytes(b'fixture')
            self.assertEqual(len(check()),7)
            with patch.dict(exit_record,signal=9), self.assertRaises(ValueError):
                check()
            with patch.dict(result['inputs'],extra='x'),self.assertRaises(ValueError):
                check()
            (evidence/'checked-replay.json').write_bytes(replay+b' ')
            with self.assertRaises(ValueError):
                check()


if __name__ == '__main__':
    unittest.main()
