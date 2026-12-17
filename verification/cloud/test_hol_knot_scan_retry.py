"""Offline source, kernel-model, paired-definition and boundary tests. No proofs."""
import copy
from io import BytesIO
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_scan_retry as run
import hol_scan_retry_exit as monitor
from hol_stage2_inductives import _all, _app, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term
from test_hol_knot_next_types import encode
from test_hol_knot_scan_value import fixture as nested_fixture

scan, types, terms = run.scan, run.scan.types, run.scan.terms


def prior():
    rows = run.semantic.root({})['ordered_units']
    ids = [rows[i-1]['unit'] for i in run.semantic.schedule(1,1350)]
    needed = {u for r in rows[1350:1363] for u in r['dependency_units']}
    return ids+sorted(needed-set(ids)-{r['unit'] for r in rows[1350:]})+[
        run.knot.ARITH_UNIT,run.irun.ARITH,run.split.AUDITOR,run.split.TERMINAL]


def templates():
    def compile_job(name,pp):
        opts = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name,command=['ocamlc',*opts,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90,outputs=[])
    def fixed(name):
        return dict(label=name,command=[name],seconds=2400 if name == 'ocamlrun' else 90,outputs=[])
    return [fixed('boot'),compile_job(run.split.AUDITOR,True),compile_job(run.split.TERMINAL,False),
            fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]


def raw(tree):
    return encode(tree).encode().hex()


def diagnostic_fixture():
    old, nested, witnesses = nested_fixture()
    old['types']['kernel_error'] = 0
    old['type_rows'].insert(0,('kernel_error',0))
    state = copy.deepcopy(old)
    proofs = {}

    def register(name,ty,body=None):
        state['constants'][name] = ty
        state['constant_rows'].insert(0,(name,ty))
        if body is not None:
            eq = _eq(ty,('c',name,ty),body)
            term = _term(raw(eq),state['types'],state['constants'],0)
            state['terms']['DEFINITION'].insert(0,term)

    for name,(_,_,ty,clauses) in types.SCHEMAS.items():
        if name == 'scan_value':
            state['type_rows'][:0] = nested['type_rows'][:4]
            state['constant_rows'][:0] = nested['constant_rows'][:28]
            state['constants'].update(nested['constants'])
            state['types'].update(nested['types'])
            state['terms']['DEFINITION'][:0] = nested['terms']['DEFINITION']
            proofs.update(witnesses)
            continue
        state['type_rows'].insert(0,(name,len(ty[2])))
        state['types'][name] = len(ty[2])
        slots = types.layout(clauses)
        space = _type('recspace',_nested('prod',*slots))
        register('_mk_'+name,_fun(space,ty))
        register('_dest_'+name,_fun(ty,space))
        aliases = []
        for i,(constructor,fields) in enumerate(clauses):
            symbol = '_' + str(500+len(state['constant_rows']))
            scheme = _fun(*fields,ty)
            register(symbol,scheme,types.body(ty,slots,i,fields))
            aliases.append((constructor,scheme,('c',symbol,scheme)))
        for row in aliases:
            register(*row)
        proofs.update(zip(types.keys(name),map(raw,types.witnesses(ty,clauses)),strict=True))
    return old,state,proofs


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prefix = prior()
        cls.pins = {}
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.prefix,cls.pins)

    def test_preview(self):
        with patch.object(run.previous,'prepare',side_effect=AssertionError), \
             patch.object(run.current,'execute',side_effect=AssertionError):
            value = run.static_preview()
        self.assertEqual([value[k] for k in ('sources','units','exports','declarations','type_witnesses')],
                         [13,15,82,208,12])
        self.assertEqual(value['plan_sha256'],scan.PLAN)
        self.assertEqual(value['observer_sha256'],scan.OBSERVER)
        self.assertEqual(value['continuation_sha256'],scan.CONTINUATION)
        self.assertTrue(value['source_only'] and value['preview_only'])
        self.assertFalse(value['predecessor_checked'] or value['proof_acceptance'] or value['full_port_complete'])
        self.assertEqual(value['source_changes'],0)
        for last in (1350,1362,1364,1363.0,True):
            with self.assertRaises(ValueError):
                run.static_preview(last)

    def test_retry_control_conflict(self):
        decoder = run.previous.previous.previous
        for path in (run.previous.__file__,decoder.__file__,decoder.base.__file__,decoder.fresh.__file__,
                     run.CLOUD/'hol_knot_scan_schedule.py',run.CLOUD/'hol_scan_schedule_exit.py'):
            self.assertIn(str(path),self.pins)
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({str(path):'0'*64})
        with patch.object(run,'SPLIT_TEMPLATE','0'*64),self.assertRaises(ValueError):
            run.split_pin()

    def test_pins(self):
        for path,digest in {**run.CHECKERS,**run.split_pin(),**run.previous.history_pin()}.items():
            self.assertEqual(self.pins[str(path)],run.sha(path))
            self.assertEqual(self.pins[str(path)],digest)
        for path,digest in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],digest)
        with patch.object(run.previous,'REV1128',None),patch.object(run.previous,'RESULT1128','e'*64):
            with self.assertRaises(ValueError):
                run.split_pin()

    def test_origins(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            for name, data in self.files.items():
                (root/name).write_bytes(data)
            scan.staged_bindings(root,self.plan)
            path = root/'scan.ml'
            path.write_bytes(path.read_bytes().replace(b'ScanUnit',b'ScanOther'))
            with self.assertRaises(ValueError):
                scan.staged_bindings(root,self.plan)
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_type_witnesses'):
            with self.assertRaises(ValueError):
                scan.render(dict(self.plan,**{key:self.plan[key][::-1]}))

    def test_registry(self):
        scan.registry(self.prefix,self.plan,self.units)
        for bad in (self.prefix[1:],self.prefix+[self.units[0]],self.prefix[:2][::-1]+self.prefix[2:],
                    [n for n in self.prefix if n != 'Con_leche']):
            with self.assertRaises(ValueError):
                scan.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            scan.continuation(self.plan,self.units[::-1])

    def test_schedule(self):
        root = Path('/synthetic')
        jobs = run.common.schedule(root,templates(),self.units,self.opens,run.split,scan)
        self.assertEqual(len(jobs),10)
        self.assertEqual(jobs[-1]['seconds'],2400)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(root/(n.lower()+s)) for n in self.units for s in ('.cmo','.cmi')])
        self.assertEqual(jobs[2]['command'][1:3],['-open','Scan'])
        self.assertEqual(jobs[3]['command'][1:5],['-open','Export_c','-open','Scan'])
        self.assertEqual(jobs[-5]['label'],'compile_'+scan.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])


class Datatypes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old,cls.new,cls.proofs = diagnostic_fixture()

    def check(self,state,proofs):
        return types.verify_diagnostic(self.old,state,proofs,run.nested.verify_scan_value)

    def test_all_six(self):
        result = self.check(self.new,self.proofs)
        self.assertEqual(result['new_constants'],72)
        self.assertEqual(result['new_definitions'],54)
        self.assertEqual(len(result['new_types']),9)
        self.assertEqual(result['new_types']['scan_result'],1)
        self.assertEqual(result['new_types']['scan_step'],2)
        self.assertEqual(len(result['constructor_links']),23)
        self.assertEqual(len(result['witnesses']),12)

    def test_slots(self):
        num = types.NUM
        for name,fields in {
            'scan_result':[types.A,types.BYTES,num],
            'scan_step':[types.RESULT,types.BYTES,types.B],
            'full_line':[num,num,num,types.VALUE],
            'full_failure':[num,num,types.BYTES],
            'full_pipeline_failure':[_type('full_failure'),_type('kernel_error')],
        }.items():
            self.assertEqual(types.layout(types.SCHEMAS[name][-1]),fields)

    def test_wrong_witness(self):
        for name in self.proofs:
            bad = dict(self.proofs)
            bad[name] = raw(('c','T',BOOL))
            with self.assertRaises(ValueError):
                self.check(self.new,bad)

    def test_wrong_registration(self):
        for key in ('constant_rows','type_rows'):
            bad = dict(self.new)
            rows = self.new[key]
            bad[key] = rows[:2][::-1]+rows[2:]
            with self.assertRaises(ValueError):
                self.check(bad,self.proofs)
        state = copy.deepcopy(self.new)
        state['terms']['DEFINITION'][0]['alpha'] = state['terms']['DEFINITION'][1]['alpha']
        with self.assertRaises(ValueError):
            self.check(state,self.proofs)

    def test_extra_primitive(self):
        bad = copy.deepcopy(self.new)
        bad['constant_rows'].insert(0,('extra',BOOL))
        with self.assertRaises(ValueError):
            self.check(bad,self.proofs)


class Terms(unittest.TestCase):
    def test_bijection(self):
        x,y = ('var','?7'), ('var','?23')
        src = ('c','scan_result_map',_fun(_fun(x,y),_type('scan_result',x),_type('scan_result',y)))
        target = terms.substitute(src,{'?7':'?88','?23':'?91'})
        self.assertEqual(terms.bijection(src,target),{'?7':'?88','?23':'?91'})
        for bad in (src,('c','different',target[2]),terms.substitute(src,{'?7':'?5','?23':'?5'}),
                    ('c','scan_result_map',_fun(types.NUM,types.NUM))):
            with self.assertRaises(ValueError):
                terms.bijection(src,bad)

    def test_paired_argument(self):
        key,num = terms.KEY,types.NUM
        params = [('v',v,num) for v in 'askbtl']
        fn = ('c','source_hKeyLt',_fun(key,key,BOOL))
        fst = ('c','FST',_fun(key,num))
        snd = ('c','SND',_fun(key,_type('prod',num,num)))
        last = ('c','SND',_fun(_type('prod',num,num),num))
        x,y = ('v','x',key),('v','y',key)
        z = ('v','z',num)
        def triple(a,b,c):
            nn = _type('prod',num,num)
            return _app(('c',',',_fun(num,nn,key)),a,_app(('c',',',_fun(num,num,nn)),b,c))
        def body(a,l):
            return _all([z],_eq(num,a,l))
        def equation(vs):
            lhs = _app(fn,triple(*vs[:3]),triple(*vs[3:]))
            return _alpha(_all(params,_eq(BOOL,lhs,body(params[0],params[5]))))
        self.assertEqual(terms.depair(fn[1],equation(params),fn[2]),
                         _alpha(('l',x,('l',y,body(_app(fst,x),_app(last,_app(snd,y)))))))
        with self.assertRaises(ValueError):
            terms.depair(fn[1],equation([params[1]]+params[1:]),fn[2])

    def test_wrong_closed_head(self):
        with self.assertRaises(ValueError):
            terms.recursive_body(('free','scan_runloop',types.NUM),'scan_runloop',types.RESULT)


class Boundary(unittest.TestCase):
    def test_phases(self):
        old = (b'CLOUD_BEGIN\nCLOUD_STAGE2_STATE_END\tHISTORY\nSPLIT_BEGIN\n'
               b'SPLIT_WITNESS\tkey\t0\t0\t33\nHABS_END\tA\t3\nCLOUD_STAGE2_STATE_END\tSPLIT\n')
        new = old+b'SCAN_BEGIN\nSCAN_LOADING\tA\nSCAN_END\nCLOUD_STAGE2_STATE_END\tSCAN\n'
        def read(log):
            return run.common.snapshots(BytesIO(old),BytesIO(log),run.STAGES,run.PROTOCOL)
        with patch.object(run.knot,'final_state',side_effect=lambda lines,phase:phase):
            self.assertEqual(read(new),('SPLIT','SCAN',[['SCAN_LOADING','A'],['SCAN_END']]))
            for token in (b'SPLIT_WITNESS',b'HABS_END',b'SCAN_BEGIN',b'SPLIT_BEGIN'):
                with self.assertRaises(ValueError):
                    read(new.replace(token,b'bad'))
            for log in (new[:-1],new+b'garbage\n',new+b'SCAN_END\n'):
                with self.assertRaises(ValueError):
                    read(log)

    def test_monitor(self):
        argv = [sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1363','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_scan_retry_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(34,'relative'),(39,'1350'),(40,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])

    def test_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1350','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class Transfer(unittest.TestCase):
    def setUp(self):
        from test_hol_knot_split_retry import EARLIER
        decoder = run.previous.previous.previous
        self.enterContext(patch.multiple(decoder.base,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(decoder,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(run.previous.previous,RESULT1001='c'*64,REV1001='d'*64))
        self.enterContext(patch.multiple(run.previous,RESULT1128='e'*64,REV1128='f'*64))
        self.enterContext(patch.multiple(run,RESULT1350='1'*64,REV1350='2'*64))
        pins = (*EARLIER,'a'*64,'c'*64,'e'*64,'1'*64)
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate(pins)]
        self.old = run.previous.lineage(self.origins[:-1],run.previous.REV1128)

    def test_ten_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1350),
                         dict(self.old,knot1350_result_sha256=run.RESULT1350,knot1350_review_sha256=run.REV1350))
        for i in range(len(self.origins)):
            modified = self.origins.copy()
            modified[i] = modified[i][0],'0'*64
            with self.assertRaises(ValueError):
                run.lineage(modified,run.REV1350)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def test_split_report(self):
        import json
        digest = run.hashlib.sha256(b'\x11').hexdigest()
        auxiliary = {str(i):'11' for i in range(11)}
        info = dict(auxiliary_witnesses=auxiliary,renamings=[],combined_registrations=dict(auxiliaries=['_14']))
        same = dict(first=1129,last=1350,commands=114,declarations=187,new_constants=194,type_witnesses=2,
                    **run.previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=run.split.PLAN,result_sha256=run.RESULT1350,
                    audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=222,registered_units=1811,exports=780,
                     new_types={'source_split_pending':0},audit_reproduced=True,new_definitions=192,renamings=0)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=run.previous.REV1128,
                      mathematical_prefix_before=1469,mathematical_prefix_after=1691,
                      mathematical_sources_before=1469,mathematical_sources_after=1691,
                      mathematical_sources_added=222,registered_units_before=1586,registered_units_after=1811,
                      closed_exports=780,bodies=dict(new_definition=133,new_recursive_definition=54),
                      new_type_operators=1,new_basic_definitions=192,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(HISTORY=[3,2715,34,83,2875],SPLIT=[3,2907,34,84,3069]),
                      generated_type_renamings=[],checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,
                      checked_history_heads=sorted(run.previous.previous.previous.DEFERRED_HEADS),
                      observer_sha256=run.split.OBSERVER,checked_constructor='SourceSplitPending',
                      checked_constructor_alias='_14',auxiliary_witness_sha256=dict.fromkeys(auxiliary,digest),
                      abbreviations=dict(snapshots=226,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        with patch.object(run,'checked_bytes',return_value=json.dumps(info).encode()):
            run.check_review(report,audit,self.origins)
            for key,value in (('type_witnesses',False),('deferred_orders',[603]),('tactic_changes',[]),
                              ('source_changes',4),('preserved_axioms',4),('checked_union_heads',[]),
                              ('checked_history_heads',[]),('checked_history_dependencies',{}),
                              ('mathematical_prefix_after',1469),('observer_sha256','0'*64),('snapshots',{}),
                              ('checked_constructor_alias','_15'),('auxiliary_witness_sha256',{})):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(dict(report,**{key:value}),audit,self.origins)
            for key,value in (('knot1128_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                              ('audit_reproduced',False),('commands',115),('contiguous_through',1128),
                              ('exports',779),('new_types',{'fake':1}),('result_sha256','0'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(report,dict(audit,**{key:value}),self.origins)


if __name__ == '__main__':
    unittest.main()
