"""Source, stream-boundary and predecessor checks. No prior build or proof process."""
from io import BytesIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_final_schedule as run
import hol_final_schedule_exit as monitor

s = run.segment


def prior():
    rows = run.semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for r in rows[1404:1417] for u in r['dependency_units']}
    return [rows[i-1]['unit'] for i in run.semantic.schedule(1,1404)] + sorted(needed-names) + [
        run.knot.ARITH_UNIT,run.irun.ARITH,run.byte.ARITH,run.committed.AUDITOR,run.committed.TERMINAL]


def templates():
    def compile_job(name,pp):
        opts = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name,command=['ocamlc',*opts,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90,outputs=[])
    def fixed(name):
        return dict(label=name,command=[name],seconds=2400 if name == 'ocamlrun' else 90,outputs=[])
    return [fixed('boot'),compile_job(run.committed.AUDITOR,True),compile_job(run.committed.TERMINAL,False),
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
        self.assertEqual(result,dict(first=1405,last=1417,sources=13,units=15,exports=77,declarations=67,
            type_witnesses=2,inductive_relations=[],relation_witnesses=0,deferred_orders=[],contiguous_through=1417,
            source_changes=0,statements_changed=0,generated_bindings=0,renamed_quotations=0,
            callback_projections=run.final.PROJECTIONS,plan_sha256=s.PLAN,observer_sha256=s.OBSERVER,
            continuation_sha256=s.CONTINUATION,preview_only=True,source_only=True,predecessor_checked=False,
            proof_acceptance=False,full_port_complete=False))
        self.assertEqual(self.plan,run.final.select(self.earlier))
        self.assertEqual(len(self.plan['inputs']),73)
        for last in [1404,1416,1418,1417.0,True]:
            with self.assertRaises(ValueError):
                run.static_preview(last)

    def test_pins(self):
        for path,digest in {**run.CHECKERS,**run.committed_pin(),**run.previous.bytes_pin()}.items():
            self.assertEqual(self.pins[str(path)],run.sha(path))
            self.assertEqual(self.pins[str(path)],digest)
        for path,digest in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],digest)
        with patch.multiple(run.previous,REV1392=None,RESULT1392='e'*64):
            with self.assertRaises(ValueError):
                run.committed_pin()
        for path in (run.previous.__file__,run.previous.normalized.__file__,run.previous.original.__file__,
                     run.committed.__file__,run.final.__file__,run.previous.previous.__file__,s.__file__):
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({path:'0'*64})

    def test_bindings(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td).resolve()
            for name,data in self.files.items():
                (path/name).write_bytes(data)
            s.staged_bindings(path,self.plan)
            for unit in (self.units[0],run.final.UNIT,self.units[-3]):
                file = path/(unit.lower()+'.ml')
                data = file.read_bytes()
                file.write_bytes(data+b' ')
                with self.subTest(unit=unit),self.assertRaises(ValueError):
                    s.staged_bindings(path,self.plan)
                file.write_bytes(data)
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_type_witnesses'):
            with self.assertRaises(ValueError):
                s.render(dict(self.plan,**{key:[]}))

    def test_registry(self):
        s.registry(self.earlier,self.plan,self.units)
        for bad in (self.earlier[1:],self.earlier+[self.units[0]],self.earlier[:2][::-1]+self.earlier[2:],
                    self.earlier[:-2]+self.earlier[-2:][::-1],self.earlier[:-3]+self.earlier[-2:]):
            with self.assertRaises(ValueError):
                s.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            s.continuation(self.plan,self.units[::-1])

    def test_schedule(self):
        root = Path('/synthetic')
        jobs = run.common.schedule(root,templates(),self.units,self.opens,run.committed,s)
        self.assertEqual(len(jobs),7)
        self.assertEqual(jobs[-1]['seconds'],2400)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(root/(n.lower()+ext)) for n in self.units for ext in ('.cmo','.cmi')])
        self.assertEqual(jobs[-5]['label'],'compile_'+s.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])
        self.assertEqual(self.opens,{key:[] for key in self.units[:-2]})

    def test_monitor(self):
        argv = [sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1417','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_final_schedule_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(43,'relative'),(48,'1404'),(49,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])
            for i in range(6,45,3):
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+argv[i+3:])

    def test_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1404','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)

    def test_boundary(self):
        old = (b'CLOUD_BEGIN\nHBYTES_GENERATED\tx\t0\t0\t11\nCLOUD_STAGE2_STATE_END\tBYTES\nCOMMITTED_BEGIN\n'
               b'COMMITTED_REGISTER\tu\t11\t22\t33\nCOMMITTED_WITNESS\tkey\t0\t0\t33\nHABS_END\tA\t4\n'
               b'CLOUD_STAGE2_STATE_END\tCOMMITTED\n')
        new = old+b'FINAL_BEGIN\nFINAL_LOADING\tA\nFINAL_END\nCLOUD_STAGE2_STATE_END\tFINAL\n'
        def read(log):
            return run.common.snapshots(BytesIO(old),BytesIO(log),run.STAGES,run.PROTOCOL)
        with patch.object(run.knot,'final_state',side_effect=lambda lines,phase:phase):
            self.assertEqual(read(new),('COMMITTED','FINAL',[['FINAL_LOADING','A'],['FINAL_END']]))
            for token in (b'HBYTES_GENERATED',b'COMMITTED_REGISTER',b'COMMITTED_WITNESS',
                          b'HABS_END',b'FINAL_BEGIN',b'COMMITTED_BEGIN'):
                with self.assertRaises(ValueError):
                    read(new.replace(token,b'bad'))
            for log in (new[:-1],new+b'garbage\n',new+b'FINAL_END\n'):
                with self.assertRaises(ValueError):
                    read(log)


    def test_target_audit_wiring(self):
        # Supply only synthetic adjacent states. Exercise the actual prefix
        # boundary, staged bindings and complete ordered target audit.
        from test_hol_final_fixture import complete
        old,new,plan,records,names,units = complete()
        self.assertEqual(plan,self.plan)
        earlier = [f'Fixture_{i}' for i in range(1872-len(names))] + names
        linked,loaded = earlier[:428],earlier[428:]
        prior_log = (b'CLOUD_REMAINING100_PASS fixture\nCLOUD_STAGE2_STATE_END\tBYTES\n'
                     b'COMMITTED_BEGIN\nCOMMITTED_REGISTER\tu\t11\t22\t33\n'
                     b'CLOUD_STAGE2_STATE_END\tCOMMITTED\n')
        prefix = run.prefix_digest(BytesIO(prior_log))
        events = []
        for row in records:
            if row[0] == 'FINAL_UNITS':
                row = row[:2]+sorted(earlier+units[:units.index(row[1])+1])
            events.append('\t'.join(row)+'\n')
        actual = prior_log + b'FINAL_BEGIN\n'+''.join(events).encode()+b'CLOUD_STAGE2_STATE_END\tFINAL\n'
        def state(lines,phase):
            self.assertEqual(lines,['CLOUD_STAGE2_STATE_END\t'+phase])
            return {'COMMITTED':old,'FINAL':new}[phase]
        with tempfile.TemporaryDirectory() as td,patch.object(run.knot,'final_state',side_effect=state):
            root = Path(td).resolve()
            for name,payload in self.files.items():
                (root/name).write_bytes(payload)
            before = root/'before.log'
            after = root/'evidence'/'fixture'/'command.log'
            after.parent.mkdir(parents=True)
            before.write_bytes(prior_log)
            after.write_bytes(actual)
            result = run.audit_run(after,before,linked,loaded,units,prefix,plan)
            self.assertEqual(len(result['exports']),77)
            self.assertEqual(len(result['declarations']),67)
            self.assertEqual(result['inherited_body_sha256'],run.previous.BODY_SHA)
            self.assertEqual(result['registrations']['new_definitions'],69)
            self.assertEqual(result['registrations']['new_constants'],71)
            self.assertEqual(result['abbreviations']['snapshots'],16)
            self.assertFalse(result['proof_acceptance'] or result['full_port_complete'])
            for bad in (actual.replace(b'COMMITTED_REGISTER',b'COMMITTED_MISSING'),
                        actual.replace(b'FINAL_COMPLETE',b'FINAL_INVALID'),
                        actual.replace(b'PASS fixture',b'PASS altered')):
                after.write_bytes(bad)
                with self.assertRaises(ValueError):
                    run.audit_run(after,before,linked,loaded,units,prefix,plan)


class Transfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from test_hol_committed_fixture import complete
        data = complete()
        cls.replay = run.committed.audit_records(*data)
        run.previous.check_bridge(data[1],data[2],cls.replay)
        cls.serialized = json.dumps(cls.replay,sort_keys=True).encode()

    def setUp(self):
        from test_hol_knot_split_retry import EARLIER
        scan = run.previous.previous.previous
        self.enterContext(patch.multiple(scan.previous.previous.previous.base,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous.previous,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous,RESULT1001='c'*64,REV1001='d'*64))
        self.enterContext(patch.multiple(scan.previous,RESULT1128='e'*64,REV1128='f'*64))
        self.enterContext(patch.multiple(scan,RESULT1350='1'*64,REV1350='2'*64))
        self.enterContext(patch.multiple(run.previous.previous,RESULT1363='3'*64,REV1363='4'*64))
        self.enterContext(patch.multiple(run.previous,RESULT1392='5'*64,REV1392='6'*64))
        self.enterContext(patch.multiple(run,RESULT1404='7'*64,REV1404='8'*64))
        pins = (*EARLIER,'a'*64,'c'*64,'e'*64,'1'*64,'3'*64,'5'*64,'7'*64)
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate(pins)]
        self.old = run.previous.lineage(self.origins[:-1],run.previous.REV1392)

    def test_thirteen_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1404),
                         dict(self.old,knot1404_result_sha256=run.RESULT1404,knot1404_review_sha256=run.REV1404))
        for i in range(len(self.origins)):
            modified = self.origins.copy()
            modified[i] = modified[i][0],'0'*64
            with self.assertRaises(ValueError):
                run.lineage(modified,run.REV1404)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def transfer(self):
        replay = self.replay
        delta = replay['registrations']
        ty = delta['new_types']
        same = dict(first=1393,last=1404,commands=7,declarations=82,new_constants=121,type_witnesses=6,
                    **run.previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=run.committed.PLAN,result_sha256=run.RESULT1404,
                    audit_sha256=run.hashlib.sha256(self.serialized).hexdigest(),runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=12,registered_units=1872,exports=99,
                     new_types=ty,audit_reproduced=True,new_definitions=115,renamings=len(replay['renamings']))
        witnesses = replay['auxiliary_witnesses']
        names = [r['name'] for r in replay['renamings']]
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=run.previous.REV1392,
                      mathematical_prefix_before=1733,mathematical_prefix_after=1745,
                      mathematical_sources_before=1733,mathematical_sources_after=1745,
                      mathematical_sources_added=12,registered_units_before=1858,registered_units_after=1872,
                      closed_exports=99,bodies=dict(new_definition=66,new_recursive_definition=16),
                      new_type_operators=3,new_basic_definitions=115,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(BYTES=[3,3247,34,96,3433],COMMITTED=[3,3362,34,99,3554]),
                      generated_type_renamings=names,checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,checked_types=ty,
                      checked_history_heads=sorted(run.previous.previous.previous.previous.HISTORY_HEADS),
                      registered_witnesses=delta['registered_witnesses'],relation_sha256=run.history.digest(replay['relation']),
                      constructor_links=delta['constructor_links'],observer_sha256=run.committed.OBSERVER,
                      auxiliary_witness_sha256={k:run.hashlib.sha256(bytes.fromhex(v)).hexdigest() for k,v in witnesses.items()},
                      abbreviations=replay['abbreviations'],binder_changes=dict(exports=[],declarations=[]),
                      alpha_renamed_exports=0,alpha_renamed_declarations=0)
        return report,audit

    def test_committed_review(self):
        report,audit = self.transfer()
        with patch.object(run,'checked_bytes',return_value=self.serialized):
            run.check_review(report,audit,self.origins)
            for key,value in (('type_witnesses',False),('deferred_orders',[603]),('checked_types',{}),
                              ('source_changes',4),('preserved_axioms',4),('checked_union_heads',[]),
                              ('checked_history_heads',[]),('checked_history_dependencies',{}),
                              ('mathematical_prefix_after',1691),('observer_sha256','0'*64),('snapshots',{}),
                              ('constructor_links',{}),('auxiliary_witness_sha256',{}),('abbreviations',{}),
                              ('registered_body_sha256','a'*64),('registered_witnesses',[]),('generated_bindings',1),
                              ('renamed_quotations',1),('relation_sha256','0'*64),('alpha_renamed_exports',1),
                              ('diagnostic_normalization',False),('diagnostic_normalization',1)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(dict(report,**{key:value}),audit,self.origins)
            for key,value in (('knot1392_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                              ('audit_reproduced',False),('commands',115),('contiguous_through',1363),
                              ('exports',81),('new_types',{'fake':1}),('result_sha256','0'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(report,dict(audit,**{key:value}),self.origins)

    def test_each_witness(self):
        report,audit = self.transfer()
        self.assertEqual(len(report['auxiliary_witness_sha256']),13)
        with patch.object(run,'checked_bytes',return_value=self.serialized):
            for name in report['auxiliary_witness_sha256']:
                bad = dict(report['auxiliary_witness_sha256'],**{name:'d'*64})
                with self.subTest(name=name),self.assertRaises(ValueError):
                    run.check_review(dict(report,auxiliary_witness_sha256=bad),audit,self.origins)


if __name__ == '__main__':
    unittest.main()
