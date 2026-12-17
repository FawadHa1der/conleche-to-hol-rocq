"""Offline split schedule tests. No compiler, proof process or prior build is used."""
from io import BytesIO
from pathlib import Path
from unittest.mock import patch
import json
import re
import sys
import tempfile
import unittest

import hol_knot_split_long as run
import hol_split_long_exit as monitor
import test_hol_knot_inductive as fixture

previous, split, common = run.previous, run.split, run.common
decoder = previous.previous
EARLIER = (*decoder.base.nat.EARLIER,decoder.base.nat.RESULT286,decoder.previous.previous.RESULT355,
           decoder.previous.RESULT567)
PINS = ('a'*64,'b'*64,'c'*64,'d'*64,'e'*64,'f'*64)


def fixture_prior():
    rows = decoder.catalogue()
    extras = {u for r in rows[1128:1350] for u in r['dependency_units']} - {r['unit'] for r in rows}
    return ([rows[i-1]['unit'] for i in run.semantic.schedule(1,1128)]
            + sorted(extras) + [run.knot.ARITH_UNIT,run.history.AUDITOR,run.history.TERMINAL])


def templates():
    def compile_job(name, pp):
        args = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name,command=['ocamlc',*args,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90,outputs=[])
    def fixed(name):
        return dict(label=name,command=[name],seconds={'ocamlrun':2400,'ocamlobjinfo':30}.get(name,90),outputs=[])
    return [fixed('boot'),compile_job(run.history.AUDITOR,True),compile_job(run.history.TERMINAL,False),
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
        self.assertEqual([preview[k] for k in ('sources','units','exports','declarations')],[222,225,780,187])
        self.assertEqual(preview['relation_witnesses'],9)
        self.assertEqual(preview['type_witnesses'],2)
        self.assertEqual(preview['deferred_orders'],[])
        self.assertEqual(preview['contiguous_through'],1350)
        self.assertEqual(preview['source_changes'],5)
        self.assertEqual(preview['statements_changed'],0)
        self.assertEqual(len(preview['tactic_changes']),8)
        self.assertEqual(preview['plan_sha256'],split.PLAN)
        self.assertEqual(preview['observer_sha256'],run.OBSERVER)
        self.assertEqual(preview['continuation_sha256'],split.CONTINUATION)
        self.assertTrue(preview['source_only'] and preview['preview_only'])
        self.assertFalse(preview['predecessor_checked'] or preview['proof_acceptance'] or preview['full_port_complete'])
        for bad in (1349,1351,1350.0,False):
            with self.assertRaises(ValueError):
                run.static_preview(bad)

    def test_pinned_inputs(self):
        self.assertEqual(len(self.plan['inputs']),678)
        self.assertEqual(sum(len(self.files[u.lower()+'.ml']) for u in self.units[1:-2]),1378174+281)
        for path,pin in {**run.CHECKERS,**run.history_pin(),**previous.decoder_pin()}.items():
            self.assertEqual(self.pins[str(path)],pin)
            self.assertEqual(run.sha(path),pin)
        for path,pin in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],pin)
        with patch.object(previous,'REV1001',None),patch.object(previous,'RESULT1001','a'*64):
            with self.assertRaises(ValueError):
                run.history_pin()

    def test_history_control_conflict(self):
        for path in (previous.__file__,decoder.__file__,decoder.base.__file__,decoder.fresh.__file__):
            self.assertIn(path,self.pins)
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({path:'0'*64})
        with patch.object(run,'HISTORY_TEMPLATE','0'*64),self.assertRaises(ValueError):
            run.history_pin()

    def test_each_edit_reversible(self):
        changed = []
        for row in self.plan['ordered_sources']:
            i = row['order']
            original = split.sources.base.local(row['source']['path']).read_bytes()
            staged = self.files[row['unit'].lower()+'.ml']
            if original != staged:
                changed.append(i)
                self.assertEqual(re.findall(rb'\x60[^\x60]*\x60',staged),re.findall(rb'\x60[^\x60]*\x60',original))
                self.assertEqual(staged.count(b'new_inductive_definition'),original.count(b'new_inductive_definition'))
                for old,new in reversed(run.tactics.edits(i)):
                    self.assertEqual(staged.count(new),1)
                    staged = staged.replace(new,old)
                self.assertEqual(staged,original)
                with self.assertRaises(ValueError):
                    run.tactics.repair(i,original+b'\n')
        self.assertEqual(changed,[1308,1314,1341,1342,1349])

    def test_arithmetic_and_cases(self):
        users = []
        for row in self.plan['ordered_sources']:
            name = row['unit']
            data = self.files[name.lower()+'.ml']
            self.assertNotRegex(data,rb'\bMAP_MAP\b')
            self.assertNotRegex(data,rb'\b(?:ASM_)?REWRITE_TAC\[\w+_run_cases\b')
            if run.irun.ARITH in self.opens[name]:
                users.append(row['order'])
                self.assertEqual(self.opens[name][-1],run.irun.ARITH)
        self.assertEqual(users,sorted(run.irun.ARITH_ROWS))
        self.assertEqual(self.files[run.irun.ARITH.lower()+'.ml'],run.irun.ARITHMETIC.read_bytes())
        self.assertEqual(self.units[0],run.irun.ARITH)

    def test_projection_observer(self):
        old = split.render(self.plan)
        updated = self.files[split.AUDITOR.lower()+'.ml']
        self.assertEqual(run.observer(old),updated)
        self.assertIn(b'| [src], [dst]',old)
        self.assertNotIn(b'| [src], [dst]',updated)
        self.assertEqual(updated.count(b'invalid generated type bijection'),1)
        self.assertEqual(updated.count(b'SPLIT_RENAME'),1)
        self.assertNotIn(b'DECODER_RENAME',updated)
        for bad in (old+b' ',updated,old.replace(b'RENAME',b'IGNORE')):
            with self.assertRaises(ValueError):
                run.observer(bad)
        with patch.object(run.fresh,'REPARSE',run.fresh.REPARSE+' '), self.assertRaises(ValueError):
            run.observer(old)
        row, = [r for r in self.plan['expected_exact_exports'] if r['name'] == run.PROJECTION]
        self.assertEqual(row['quotation_sha256'],'cbfa39daa8ad6967f356beadd6967b59ebf16892edca351a6d8706a85e2e0302')
        self.assertEqual(self.plan['ordered_sources'][1277-1129]['unit'],row['unit'])

    def test_source_bodies_and_registered_heads(self):
        observer = self.files[split.AUDITOR.lower()+'.ml']
        control = split.continuation(self.plan,self.units)
        self.assertEqual(observer.count(b'check "RULES" name'),3)
        self.assertEqual(control.count(b'SPLIT_REGISTER'),1)
        self.assertIn(b'the_inductive_definitions',control)
        names = run.irun.audit.names(self.plan)
        self.assertEqual(len(names),11)
        for name in names:
            self.assertEqual(observer.count(f'("{name}", {name})'.encode()),1)
        for r in self.plan['expected_inductive_bindings']:
            self.assertIn(json.dumps(r['quotation']).encode(),observer)
            self.assertIn(json.dumps(r['unit']).encode(),control)
        with self.assertRaises(ValueError):
            split.continuation(self.plan,self.units[:-1])
        with self.assertRaises(ValueError):
            split.render(dict(self.plan,expected_inductive_bindings=[]))

    def test_registry_rejects_dropped_or_reordered_history(self):
        split.registry(self.prior,self.plan,self.units)
        for bad in (self.prior[1:],self.prior[:-1],self.prior[:-3]+self.prior[-2:],
                    [u for u in self.prior if u!=decoder.DEFERRED[0]]):
            with self.assertRaises(ValueError):
                split.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            split.registry(self.prior,self.plan,self.units[1:])

    def test_staged_source_bindings(self):
        directory = Path(__file__).resolve().parent
        with tempfile.TemporaryDirectory(dir=None if directory==run.CLOUD else directory) as folder:
            stage = Path(folder)
            for key,data in self.files.items():
                (stage/key).write_bytes(data)
            split.staged_bindings(stage,self.plan)
            for name in ('source_actual_cached_fresh_formers.ml','source_fueled_split.ml',
                         'hol_knot_install_arithmetic.ml'):
                (stage/name).write_bytes(self.files[name]+b'\n')
                with self.assertRaises(ValueError):
                    split.staged_bindings(stage,self.plan)
                (stage/name).write_bytes(self.files[name])

    def test_exact_change(self):
        build = Path('/synthetic/target')
        earlier = templates()
        old = common.schedule(build,earlier,self.units,self.opens,run.history,split)
        new = run.long_schedule(build,earlier,self.units,self.opens)
        self.assertEqual(earlier,templates())
        self.assertEqual(old[-1]['seconds'],2400)
        self.assertEqual(new,old[:-1]+[dict(old[-1],seconds=3600)])
        self.assertEqual([j['seconds'] for j in new],[90]*112+[30,3600])
        for i,field,value in [(0,'seconds',91),(-3,'seconds',90.0),(-2,'seconds',90),
                              (-1,'seconds',3600),(-1,'seconds',2400.0),(-2,'label','custom')]:
            bad = templates()
            bad[i][field] = value
            with self.subTest(i=i,key=field),self.assertRaises(ValueError):
                run.long_schedule(build,bad,self.units,self.opens)
        for name in ('hol_knot_split_retry.py','hol_split_retry_exit.py','hol_parallel_hashes.py'):
            path = str(run.CLOUD/name)
            self.assertIn(path,self.pins)
            with self.subTest(name=name),self.assertRaises(ValueError):
                run.controls({path:'0'*64})

    def test_schedule(self):
        build = Path('/synthetic/target')
        jobs = common.schedule(build,templates(),self.units,self.opens,run.history,split)
        self.assertEqual(len(jobs),114)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(build/(name.lower()+ext)) for name in self.units for ext in ('.cmo','.cmi')])
        self.assertEqual(jobs[-5]['label'],'compile_'+split.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])

    def test_synthetic_auxiliary_delta(self):
        old,new,proofs,_ = fixture.fixture(self.plan)
        reduced,subset,counts = run.irun.audit.ordinary_view(old,new,self.plan,proofs)
        self.assertEqual(len(reduced['constant_rows'])-len(old['constant_rows']),187)
        self.assertEqual(len(reduced['terms']['DEFINITION']),187)
        self.assertEqual(subset['expected_type_bindings'],[])
        records = []
        for r in self.plan['expected_inductive_bindings']:
            records.extend([['SPLIT_LOADING',r['unit']],['SPLIT_REGISTER',r['unit'],*(proofs[k] for k in r['witnesses'])]])
        self.assertEqual(split.registrations(records,self.plan,proofs),records[::2])
        for bad in (records[:-1],records+records[1:2],records[2:]+records[:2]):
            with self.assertRaises(ValueError):
                split.registrations(bad,self.plan,proofs)
        ordinary = dict(new_types={},new_constants=187,new_definitions=187)
        def check(proofs,counts):
            return split.combined(dict(witnesses={},registrations=ordinary),self.plan,proofs,counts)
        report = check(proofs,counts)
        self.assertEqual(report['registrations'],dict(new_types={'source_split_pending':0},new_constants=194,
                                                     new_definitions=192))
        self.assertEqual(len(report['auxiliary_witnesses']),11)
        self.assertEqual(list(report['witnesses']),self.plan['expected_type_witnesses'])
        for k in proofs:
            with self.assertRaises(ValueError):
                run.irun.audit.ordinary_view(old,new,self.plan,dict(proofs,**{k:'00'}))
        with self.assertRaises(ValueError):
            check(proofs,dict(counts,new_constants=193))
        with self.assertRaises(ValueError):
            check(dict(reversed(proofs.items())),counts)


class Boundary(unittest.TestCase):
    def test_adjacent_phases(self):
        prior = (b'CLOUD_BEGIN\nCLOUD_STAGE2_STATE_END\tNAT\nLFP_BEGIN\nCLOUD_STAGE2_STATE_END\tLFP\n'
                 b'IRUN_BEGIN\nIRUN_WITNESS\tkey\t0\t0\t33\nCLOUD_STAGE2_STATE_END\tIRUN\nDECODER_BEGIN\n'
                 b'HABS_END\tBEFORE\t3\nCLOUD_STAGE2_STATE_END\tDECODER\nHISTORY_BEGIN\nHISTORY_END\n'
                 b'CLOUD_STAGE2_STATE_END\tHISTORY\n')
        now = prior+b'SPLIT_BEGIN\nSPLIT_LOADING\tA\nSPLIT_END\nCLOUD_STAGE2_STATE_END\tSPLIT\n'
        def read(log):
            return common.snapshots(BytesIO(prior),BytesIO(log),run.STAGES,run.PROTOCOL)
        with patch.object(run.knot,'final_state',side_effect=lambda lines,phase:phase):
            self.assertEqual(read(now),('HISTORY','SPLIT',[['SPLIT_LOADING','A'],['SPLIT_END']]))
            for old in (b'IRUN_WITNESS',b'HABS_END',b'DECODER_BEGIN',b'HISTORY_END',b'SPLIT_BEGIN'):
                with self.assertRaises(ValueError):
                    read(now.replace(old,b'bad'))
            for log in (now[:-1],now+b'garbage\n',now+b'SPLIT_END\n'):
                with self.assertRaises(ValueError):
                    read(log)

    def test_summary(self):
        with patch.object(run.current,'reconstruct',return_value={'commands':114}) as check:
            result = run.reconstruct(Path('/synthetic/target'),1350,run.prepare,{})
        check.assert_called_once_with(Path('/synthetic/target'),1129,1350,run.prepare,run.audit_run,{})
        self.assertEqual(result,dict(commands=114,**run.summary()))

    def test_monitor(self):
        argv=[sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1350','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_split_long_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(31,'relative'),(36,'1349'),(37,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])

    def test_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1128','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class Transfer(unittest.TestCase):
    def setUp(self):
        a,b,c,d,e,f = PINS
        self.enterContext(patch.multiple(decoder.base,RESULT715=a,REV715=b))
        self.enterContext(patch.multiple(decoder,RESULT715=a,REV715=b))
        self.enterContext(patch.multiple(previous,RESULT1001=c,REV1001=d))
        self.enterContext(patch.multiple(run,RESULT1128=e,REV1128=f))
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate((*EARLIER,a,c,e))]
        self.old = previous.lineage(self.origins[:-1],d)

    def test_nine_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1128),
                         dict(self.old,knot1128_result_sha256=run.RESULT1128,knot1128_review_sha256=run.REV1128))
        for i in range(len(self.origins)):
            changed = self.origins.copy()
            changed[i] = (changed[i][0],'0'*64)
            with self.assertRaises(ValueError):
                run.lineage(changed,run.REV1128)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def test_history_review(self):
        same = dict(first=1002,last=1128,commands=124,declarations=16,new_constants=16,type_witnesses=0,
                    **previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=run.history.PLAN,result_sha256=run.RESULT1128,
                    audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=131,registered_units=1586,exports=261,new_types={},
                     audit_reproduced=True,new_definitions=16,renamings=0)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=previous.REV1001,
                      mathematical_prefix_before=943,mathematical_prefix_after=1469,
                      mathematical_sources_before=1338,mathematical_sources_after=1469,
                      mathematical_sources_added=131,registered_units_before=1453,registered_units_after=1586,
                      closed_exports=261,bodies=dict(new_definition=14,new_recursive_definition=2),
                      new_type_operators=0,new_basic_definitions=16,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(DECODER=[3,2699,34,83,2859],HISTORY=[3,2715,34,83,2875]),
                      generated_type_renamings=[],checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,checked_history_heads=run.HISTORY_HEADS,
                      source_changes=0,observer_sha256=run.history.OBSERVER,
                      abbreviations=dict(snapshots=134,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        run.check_review(report,audit,self.origins)
        for key,value in (('restored_orders',[]),('deferred_orders',[603]),('type_witnesses',False),
                          ('source_changes',1),('preserved_axioms',4),('checked_union_heads',[]),
                          ('checked_history_heads',[]),('checked_history_dependencies',{}),
                          ('mathematical_prefix_after',943),('observer_sha256','0'*64),('snapshots',{})):
            with self.subTest(key=key),self.assertRaises(ValueError):
                run.check_review(dict(report,**{key:value}),audit,self.origins)
        for key,value in (('knot1001_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                          ('audit_reproduced',False),('commands',125),('contiguous_through',1001),
                          ('exports',260),('new_types',{'fake':1}),('result_sha256','0'*64)):
            with self.subTest(key=key),self.assertRaises(ValueError):
                run.check_review(report,dict(audit,**{key:value}),self.origins)


if __name__ == '__main__':
    unittest.main()
