"""Source and predecessor-boundary tests for 1364–1392. No replay or process launch."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_bytes_retry as run
import hol_bytes_retry_exit as monitor

s = run.segment


def prior():
    rows = run.semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for r in rows[1363:1392] for u in r['dependency_units']}
    return [rows[i-1]['unit'] for i in run.semantic.schedule(1,1363)] + sorted(needed-names) + [
        run.knot.ARITH_UNIT,run.irun.ARITH,run.scan.AUDITOR,run.scan.TERMINAL]


def templates():
    def compile_job(name,pp):
        opts = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name,command=['ocamlc',*opts,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90,outputs=[])
    def fixed(name):
        return dict(label=name,command=[name],seconds=2400 if name == 'ocamlrun' else 90,outputs=[])
    return [fixed('boot'),compile_job(run.scan.AUDITOR,True),compile_job(run.scan.TERMINAL,False),
            fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.earlier = prior()
        cls.pins = {}
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.earlier,cls.pins)

    def test_preview(self):
        with patch.object(run.previous,'prepare',side_effect=AssertionError), \
             patch.object(run.current,'execute',side_effect=AssertionError):
            result = run.static_preview()
        self.assertEqual(result,dict(first=1364,last=1392,sources=29,units=32,exports=213,declarations=62,
            generated_bindings=2,source_changes=2,renamed_quotations=5,statements_changed=0,
            inductive_relations=[],relation_witnesses=0,type_witnesses=6,deferred_orders=[],contiguous_through=1392,
            plan_sha256=s.PLAN,observer_sha256=s.OBSERVER,continuation_sha256=s.CONTINUATION,
            preview_only=True,source_only=True,predecessor_checked=False,proof_acceptance=False,full_port_complete=False))
        for last in [1363,1391,1393,1392.0,True]:
            with self.assertRaises(ValueError):
                run.static_preview(last)

    def test_retry_control_conflict(self):
        decoder = run.previous.previous.previous.previous
        for path in (run.previous.__file__,decoder.__file__,decoder.base.__file__,decoder.fresh.__file__,
                     run.CLOUD/'hol_knot_bytes_schedule.py',run.CLOUD/'hol_bytes_schedule_exit.py'):
            self.assertIn(str(path),self.pins)
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({str(path):'0'*64})
        with patch.object(run,'SCAN_TEMPLATE','0'*64),self.assertRaises(ValueError):
            run.scan_pin()

    def test_pins(self):
        for path,digest in {**run.CHECKERS,**run.scan_pin(),**run.previous.split_pin()}.items():
            self.assertEqual(self.pins[str(path)],run.sha(path))
            self.assertEqual(self.pins[str(path)],digest)
        for path,digest in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],digest)
        self.assertEqual(self.pins[str(s.prelude.PIN)],s.tail.PRELUDE)
        with patch.multiple(run.previous,REV1350=None,RESULT1350='e'*64):
            with self.assertRaises(ValueError):
                run.scan_pin()

    def test_bindings(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td).resolve()
            for name,data in self.files.items():
                (path/name).write_bytes(data)
            s.staged_bindings(path,self.plan)
            for name in [s.ARITHMETIC.name,'source_hoist_index.ml','source_hoist_targets.ml',
                         'source_prelude_bytes.ml','source_preparation.ml']:
                file = path/name
                data = self.files[name]
                file.write_bytes(data.replace(s.mapping.NEW.encode(),s.mapping.OLD.encode()) if
                                 name.startswith('source_hoist') else data+b' ')
                with self.subTest(name=name),self.assertRaises(ValueError):
                    s.staged_bindings(path,self.plan)
                file.write_bytes(data)
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','prelude_bindings','expected_type_witnesses'):
            with self.assertRaises(ValueError):
                s.render(dict(self.plan,**{key:self.plan[key][::-1]}))

    def test_registry(self):
        s.registry(self.earlier,self.plan,self.units)
        for bad in (self.earlier[1:],self.earlier+[self.units[0]],self.earlier[:2][::-1]+self.earlier[2:],
                    self.earlier[:-2]+self.earlier[-2:][::-1]):
            with self.assertRaises(ValueError):
                s.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            s.continuation(self.plan,self.units[::-1])

    def test_schedule(self):
        root = Path('/synthetic')
        jobs = run.common.schedule(root,templates(),self.units,self.opens,run.scan,s)
        self.assertEqual(len(jobs),12)
        self.assertEqual(jobs[-1]['seconds'],2400)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(root/(n.lower()+ext)) for n in self.units for ext in ('.cmo','.cmi')])
        self.assertEqual(jobs[-5]['label'],'compile_'+s.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])
        self.assertEqual({row['order']:self.opens[row['unit']] for row in self.plan['ordered_sources']
                          if self.opens[row['unit']]},{i:[s.ARITH] for i in (1381,1390,1391)})
        self.assertEqual(self.units[0],s.ARITH)
        self.assertNotIn(b'new_axiom',self.files[s.ARITHMETIC.name])

    def test_monitor(self):
        argv = [sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1392','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_bytes_retry_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(37,'relative'),(42,'1363'),(43,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])

    def test_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1363','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class Transfer(unittest.TestCase):
    def setUp(self):
        from test_hol_knot_split_retry import EARLIER
        scan = run.previous
        self.enterContext(patch.multiple(scan.previous.previous.previous.base,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous.previous,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous,RESULT1001='c'*64,REV1001='d'*64))
        self.enterContext(patch.multiple(scan.previous,RESULT1128='e'*64,REV1128='f'*64))
        self.enterContext(patch.multiple(scan,RESULT1350='1'*64,REV1350='2'*64))
        self.enterContext(patch.multiple(run,RESULT1363='3'*64,REV1363='4'*64))
        pins = (*EARLIER,'a'*64,'c'*64,'e'*64,'1'*64,'3'*64)
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate(pins)]
        self.old = scan.lineage(self.origins[:-1],scan.REV1350)

    def test_eleven_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1363),
                         dict(self.old,knot1363_result_sha256=run.RESULT1363,knot1363_review_sha256=run.REV1363))
        for i in range(len(self.origins)):
            modified = self.origins.copy()
            modified[i] = modified[i][0],'0'*64
            with self.assertRaises(ValueError):
                run.lineage(modified,run.REV1363)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def test_scan_report(self):
        digest = run.hashlib.sha256(b'\x11').hexdigest()
        auxiliary = {str(i):'11' for i in range(12)}
        info = dict(witnesses=auxiliary,renamings=[],registrations=dict(constructor_links={'ScanUnit':'_176'}),
                    sorted_closure={'parameter':'R'})
        ty = {name:len(v[2][2]) for name,v in run.scan.types.SCHEMAS.items()}
        ty.update(list_1=0,prod_2=0,list_3=0)
        same = dict(first=1351,last=1363,commands=10,declarations=208,new_constants=280,type_witnesses=12,
                    **run.previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=run.scan.PLAN,result_sha256=run.RESULT1363,
                    audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=13,registered_units=1826,exports=82,
                     new_types=ty,audit_reproduced=True,new_definitions=262,renamings=0)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=run.previous.REV1350,
                      mathematical_prefix_before=1691,mathematical_prefix_after=1704,
                      mathematical_sources_before=1691,mathematical_sources_after=1704,
                      mathematical_sources_added=13,registered_units_before=1811,registered_units_after=1826,
                      closed_exports=82,bodies=dict(new_definition=174,new_recursive_definition=34),
                      new_type_operators=9,new_basic_definitions=262,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(SPLIT=[3,2907,34,84,3069],SCAN=[3,3169,34,93,3349]),
                      generated_type_renamings=[],checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,checked_types=ty,
                      checked_history_heads=sorted(run.previous.previous.HISTORY_HEADS),
                      paired_definitions={k:list(v[2]) for k,v in run.scan.terms.PAIRED.items()},
                      sorted_closure_sha256=run.history.digest(info['sorted_closure']),
                      scan_value_sha256='55874f89325ebe9ddaa6be3114a9319318b7b4b0658ce4df89cdb8b8a25d0561',
                      constructor_links=info['registrations']['constructor_links'],
                      observer_sha256=run.scan.OBSERVER,auxiliary_witness_sha256=dict.fromkeys(auxiliary,digest),
                      abbreviations=dict(snapshots=16,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        with patch.object(run,'checked_bytes',return_value=json.dumps(info).encode()):
            run.check_review(report,audit,self.origins)
            for key,value in (('type_witnesses',False),('deferred_orders',[603]),('checked_types',{}),
                              ('source_changes',4),('preserved_axioms',4),('checked_union_heads',[]),
                              ('checked_history_heads',[]),('checked_history_dependencies',{}),
                              ('mathematical_prefix_after',1691),('observer_sha256','0'*64),('snapshots',{}),
                              ('constructor_links',{}),('auxiliary_witness_sha256',{}),('paired_definitions',{}),
                              ('sorted_closure_sha256','a'*64),('scan_value_sha256','b'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(dict(report,**{key:value}),audit,self.origins)
            for key,value in (('knot1350_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                              ('audit_reproduced',False),('commands',115),('contiguous_through',1350),
                              ('exports',81),('new_types',{'fake':1}),('result_sha256','0'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(report,dict(audit,**{key:value}),self.origins)


if __name__ == '__main__':
    unittest.main()
