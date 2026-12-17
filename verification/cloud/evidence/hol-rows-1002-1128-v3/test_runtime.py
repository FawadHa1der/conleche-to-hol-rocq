"""Offline negative checks. Traces are fabricated fixtures and provide no proof credit."""
from collections import deque
from contextlib import chdir
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r

with chdir(r.CLOUD.parents[1]):
    import hol_knot_history_retry as driver
    from test_hol_knot_history_retry import templates
from test_hol_knot_inductive import fixture, raw
from test_hol_knot_abbrevs import records
from test_hol_knot_lfp_segment import letter_codes
from hol_stage2_inductives import _fun, _eq, _all, _app, _bind
from hol_stage2_linux_audit_v1 import BOOL, _alpha


def synthetic(plan,prior,units):
    """Use actual statement IDs and order with reduced typed terms for both checkers."""
    previous = r.prior_checker().prior_checker().base
    source = previous.recipe(previous.controls.preview_prefix(568),568)[0]
    old = fixture(source)[1]
    for head,i in r.h.history.OWNERS.items():
        if i<=1001:
            old['constants'][head] = BOOL
    old['constant_rows'] = list(old['constants'].items())
    new = deepcopy(old)
    true = ('c','T',BOOL)
    output = [['HISTORY_EXPORT',e['name'],'0','0',raw(true),raw(true)]
              for e in plan['expected_exact_exports']]
    def poly(symbol):
        t = ('var',symbol)
        x = ('v','x',t)
        return raw(_all([x],_eq(t,x,x)))
    output[0][4:] = [poly('?96')]*2
    output.insert(0,['HISTORY_RENAME',output[0][1],'?8','?96',poly('?8')])
    for item in plan['expected_exact_declaration_bindings']:
        label,head = item['name'],item['head']
        const = ('c',head,BOOL)
        theorem = raw(_eq(BOOL,const,true))
        body = true
        if item['kind'] == 'new_recursive_definition':
            code,ty = letter_codes(head)
            f,n = ('v','f',_fun(ty,BOOL)),('v','n',ty)
            predicate = _bind(None,[f],_all([n],_eq(BOOL,_app(f,n),true)))
            choice = ('c','@',_fun(_fun(f[2],BOOL),f[2]))
            body = _app(choice,predicate,code)
            opened = raw(_eq(BOOL,('v',head,BOOL),true))
            output.append(['HISTORY_HEAD',label,head,opened])
        new['constants'][head] = BOOL
        new['constant_rows'].insert(0,(head,BOOL))
        new['terms']['DEFINITION'].insert(0,dict(alpha=_alpha(_eq(BOOL,const,body)),free_variables=0))
        output.append(['HISTORY_DECLARATION',label,'0','0',theorem,theorem])
    rows = []
    abbr = driver.irun.abbrevs
    table = {**abbr.PRIOR,abbr.PIN:abbr.PIN_TYPE}
    for label,u,*fields in records(units,table):
        row = [label.replace('NEXT_','HISTORY_'),u,*fields]
        rows.append(row)
        if row == ['HISTORY_LOADING',r.h.AUDITOR]:
            rows.extend([*output,['HISTORY_COMPLETE']])
        elif row == ['HISTORY_LOADING',r.h.TERMINAL]:
            rows.append(['HISTORY_END'])
        elif row[0] == 'HISTORY_UNITS':
            row.extend(sorted(prior+units[:units.index(u)+1]))
    audit = driver.history.audit_records(old,new,plan,deepcopy(rows),prior,units)
    summary = dict(renamings=1,exports=261,declarations=16)
    return old,new,json.loads(r.encoded(audit)),summary,rows,output


class Runtime(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = r.h.preview_prefix()
        cls.plan,cls.files,cls.units,cls.opens,cls.control = r.h.recipe(cls.prior)
        cls.data = synthetic(cls.plan,cls.prior,cls.units)
        cls.install = r.prior_checker()

    def test_template_and_pins(self):
        monitor,pin = r.checker_pins()
        self.assertEqual(pin,r.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'RESULT1001',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.prior_checker()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins()
        with patch.object(r,'REV1001','1'*64),patch.object(r,'RESULT1001',None),self.assertRaises(ValueError):
            r.checker_pins()

    def test_v3_handoff(self):
        self.assertEqual(self.install.HERE.name,'hol-rows-716-1001-v3')
        self.assertEqual(self.install.DRIVER.name,'hol_knot_decoder_retry.py')
        self.assertEqual(self.install.controls.V2_OBSERVER_SHA,r.d.OBSERVER_SHA)
        self.assertNotEqual(self.install.controls.OBSERVER_SHA,r.d.OBSERVER_SHA)
        with patch.dict(r.PINS,{r.FOLDER/'review.py':'0'*64}),self.assertRaises(ValueError):
            r.prior_checker()

    def test_source_and_commands(self):
        actual = driver.selection(self.prior,{})
        self.assertEqual(actual[0],self.plan)
        self.assertEqual(actual[1],{k:v for k,v in self.files.items() if k!='knot-plan.json'})
        self.assertEqual(actual[2],self.units)
        self.assertEqual(list(actual[3].items()),list(self.opens.items()))
        self.assertEqual(driver.history.continuation(self.plan,self.units),self.control)
        earlier = templates()
        jobs = r.schedule(dict(commands=earlier),self.units,self.opens)
        regenerated = driver.common.schedule(r.BUILD,earlier,self.units,self.opens,driver.decoder,driver.history)
        self.assertEqual(jobs,[(x['label'],x['command'],set(x['outputs'])) for x in regenerated])
        self.assertEqual(len(jobs),124)
        earlier[-4]['label'] = 'compile_wrong'
        with self.assertRaisesRegex(ValueError,'decoder templates'):
            r.schedule(dict(commands=earlier),self.units,self.opens)

    def test_lineage(self):
        irun = self.install.prior_checker().base
        lfp = irun.prior_checker()
        pair715 = dict(RESULT715='a'*64,REV715='b'*64)
        pair1001 = dict(RESULT1001='c'*64,REV1001='d'*64)
        with patch.multiple(driver.previous.base,**pair715),patch.multiple(self.install,**pair715),patch.multiple(driver.previous,**pair715), \
             patch.multiple(r,**pair1001),patch.multiple(driver,**pair1001):
            origin,args = r.lineage(self.install,irun,lfp)
            paths = [(Path(x),y) for x,y in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(origin,driver.lineage(paths,r.REV1001))
            self.assertEqual(len(origin),15)
            argv = [sys.executable,'-B','-u',driver.__file__]
            argv[-1] = 'verification/cloud/'+r.DRIVER.name
            argv += ['--build',str(r.BUILD),*args,'--review-sha256',r.REV1001,'--last','1128','--execute']
            monitor = r.load('_exit',r.MONITOR,r.d.read(r.MONITOR,r.PINS[r.MONITOR]))
            monitor._execution(argv)
            with self.assertRaises(ValueError):
                monitor._execution(argv[:-2]+['1127','--execute'])

    def test_review_summary(self):
        checked = dict(first=1002,last=1128,commands=124,registered_units=1586,sources=131,
                exports=261,declarations=16,new_definitions=16,new_constants=16,**driver.summary(),
                type_witnesses=0,new_types={},audit_reproduced=True,plan_sha256=r.h.PLAN_SHA,
                proof_acceptance=False,full_port_complete=False,renamings=1,result_sha256='a'*64,
                audit_sha256='b'*64,runtime_log_sha256='c'*64)
        r.check_summary(checked,{},range(1453),self.units)
        for key,bad in [('restored_orders',[]),('deferred_orders',[603]),('registered_units',1585),
                        ('sources',127),('type_witnesses',False),('renamings',True),('extra',2),
                        ('audit_reproduced',1),('new_definitions',15),('result_sha256','missing')]:
            with self.subTest(key=key),self.assertRaises(ValueError):
                r.check_summary({**checked,key:bad},{},range(1453),self.units)

    def test_history_inventory_and_receipt_map(self):
        from tempfile import TemporaryDirectory
        from contextlib import ExitStack
        from unittest.mock import Mock
        lfp = self.install.prior_checker().base.prior_checker()
        irun = self.install.prior_checker().base
        boot = self.install.ext.BOOT
        monitor,driver_hash = r.checker_pins()
        controls = {}
        driver.selection(self.prior,controls)
        loaded = ['Fixture_'+str(n) for n in range(1023)]+r.h.PREVIOUS
        earlier = ['Base_'+str(n) for n in range(428)]
        location = None if r.HERE.parent.name == 'evidence' else r.HERE
        with TemporaryDirectory(dir=location) as tmp,ExitStack() as stack:
            path = Path(tmp).resolve()
            prior,build,folder,here = [path/x for x in ('earlier','history','receipts','new')]
            for item in (prior,build,folder,here):
                item.mkdir()
            stack.enter_context(patch.multiple(r,BUILD=build,PRIOR=prior,
                    FOLDER=folder,OLD=folder/'component-review.json',HERE=here,
                    RESULT1001='c'*64,REV1001='d'*64))
            stack.enter_context(patch.multiple(self.install,RESULT715='a'*64,REV715='b'*64))
            # The deployed driver stays a frozen template during this fixture.
            stack.enter_context(patch.object(self.install,'checker_pins',
                                return_value=r.digest(self.install.DRIVER.read_bytes())))
            for name in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
                (folder/name).write_bytes(name.encode())
            old = {str(self.install.DRIVER):self.install.DRIVER_SHA,str(prior/'fixture.ml'):'staged',str(prior/boot):'bootstrap',
                   str(prior/'knot-plan.json'):'old plan'}
            for p,pin in {**driver.previous.CHECKERS,**driver.current.supervisor_files()}.items():
                old[str(p)] = pin
            for name in loaded:
                for ext in ('.cmi','.cmo'):
                    leaf = name.lower()+ext
                    old[str(prior/leaf)] = leaf
            previous = dict(loaded_units=loaded,baseline_units=earlier,commands=templates(),inputs=old,
                            audit_sha256='e'*64,stage3_review_sha256='f'*64)
            saved = dict(review_sha256='4'*64,runtime_log_sha256='5'*64)
            files = dict(self.files,**{boot:b'synthetic control'})
            for name,body in files.items():
                (build/name).write_bytes(body)
            expected = r.inventory(self.install,lfp,previous,prior/'command.log',saved,self.plan,files,driver_hash)
            self.assertTrue(controls.items() <= expected.items())
            for key in [self.install.DRIVER,self.install.MONITOR,*self.install.ORIGINAL]:
                with patch.dict(old,{str(key):'0'*64}),self.subTest(key=key),self.assertRaises(ValueError):
                    r.inventory(self.install,lfp,previous,prior/'command.log',saved,self.plan,files,driver_hash)
            self.assertEqual(expected[str(build/'fixture.ml')],'staged')
            self.assertEqual(expected[str(build/boot)],r.digest(files[boot]))
            self.assertNotIn(str(prior/'fixture.ml'),expected)
            self.assertNotIn(str(prior/boot),expected)
            for i,u in enumerate(loaded):
                for ext in ('.cmi','.cmo'):
                    obj = u.lower()+ext
                    self.assertEqual(expected[str(build/obj)],obj)
                    self.assertEqual(str(prior/obj) in expected,i>=737)
            jobs = r.schedule(previous,self.units,self.opens)
            inputs = expected.copy()
            commands = []
            for label,args,outputs in jobs:
                generated = {x:'3'*64 for x in outputs}
                inputs.update(generated)
                commands.append(dict(label=label,command=args,outputs=generated,
                                     runner_sha256=self.install.PARALLEL_SHA))
            origins,_ = r.lineage(self.install,irun,lfp)
            def save(path,data):
                path.write_bytes(r.encoded(data))
                return r.digest(path.read_bytes())
            common = dict(first=1002,last=1128,proof_acceptance=False,full_port_complete=False,
                          **origins,audit_sha256=save(build/'knot-audit.json',self.data[2]))
            result = dict(commands=commands,inputs=inputs,baseline_units=earlier,
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review',**common)
            summary = dict(commands=124,registered_units=1586,sources=131,
                           new_definitions=16,new_constants=16,**driver.summary(),**self.data[3],
                           type_witnesses=0,new_types={},audit_reproduced=True,plan_sha256=r.h.PLAN_SHA,
                           runtime_log_sha256='c'*64,**common)
            monitor = Mock(DRIVER=monitor.DRIVER)
            monitor.verify.side_effect = lambda argv: dict(wait_status=0,exit_code=0,signal=None,
                                                         result_sha256=summary['result_sha256'])
            stack.enter_context(patch.object(lfp,'receipts',return_value=build/'synthetic.log'))
            def verify():
                summary['result_sha256'] = save(build/'knot-result.json',result)
                save(here/'checked-replay.json',summary)
                return r.verify_evidence(self.install,irun,lfp,monitor,previous,files,self.units,
                                         jobs,expected.copy())
            self.assertEqual(verify()[:3],(summary,result,self.data[2]))
            with patch.dict(commands[3],runner_sha256='5'*64),self.assertRaisesRegex(ValueError,'wrong job'):
                verify()
            with patch.dict(inputs,extra='5'*64),self.assertRaisesRegex(ValueError,'unexpected input'):
                verify()
            (build/'extra.cmo').write_bytes(b'unlisted')
            with self.assertRaisesRegex(ValueError,'unexpected staged provider'):
                verify()

    def test_protocol(self):
        self.assertEqual(set((*r.d.PREFIXES,'HISTORY_')),set(driver.PROTOCOL))
        def trace(lines):
            return r.protocol(io.BytesIO(('\n'.join(lines)+'\n').encode()))
        rows = self.data[4]
        base = ['NAT_BEGIN','LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN',
                *['\t'.join([k,r.d.TERMINAL,*fields]) for k,_,*fields in rows[:4]],
                'CLOUD_STAGE2_STATE_END\tDECODER\t3\t2699\t34\t83\t2859']
        raw = ['\t'.join(vals) for vals in rows]
        stream = trace(base+['HISTORY_BEGIN']+raw)
        state,abbr = r.boundary(trace(base),stream)
        self.assertEqual(state,[base[-1]])
        def read(events):
            return r.observer_rows(events,abbr,self.prior,self.units)
        self.assertEqual(list(read(stream)),self.data[5])
        for bad in (base[:-1],base+['trailing'],base+['HISTORY_REGISTER'],['HISTORY_BEGIN']+base,
                    base+['CLOUD_STAGE2_STATE_END\tIRUN\t0'],['Fatal error: ...']+base):
            with self.assertRaises(ValueError):
                r.boundary(trace(base),trace(bad+['HISTORY_BEGIN']))
        for bad in (raw[1:],raw[:-1],['HISTORY_REGISTER',*raw],raw[:1]+[raw[1]+'00']+raw[2:],
                    [s for s in raw if s!='HISTORY_END'],[s for s in raw if s!='HISTORY_COMPLETE']):
            with self.assertRaises(ValueError):
                read(iter(bad))

    def test_formula_bodies(self):
        old,new,audit,summary,_,rows = self.data
        def check(trace=rows,state=new,record=audit,middle=old):
            return r.mathematical_review(middle,state,self.plan,record,summary,deque(trace))
        detail = check()
        self.assertEqual(detail['bodies'],dict(new_definition=14,new_recursive_definition=2))
        self.assertEqual(set(detail['checked_history_heads']),r.d.PENDING_HEADS)
        self.assertEqual(detail['generated_type_renamings'],[rows[0][1]])
        for bad in (rows[1:],rows[:-1],rows+[['HISTORY_REGISTER']],list(reversed(rows))):
            with self.assertRaises(ValueError):
                check(bad)
        for field in ('HISTORY_RENAME','HISTORY_EXPORT','HISTORY_HEAD','HISTORY_DECLARATION'):
            bad = deepcopy(rows)
            row = next(x for x in bad if x[0] == field)
            row[-1] = '00'
            with self.assertRaises(ValueError):
                check(bad)
        for key in ('DEFINITION','AXIOM','REWRITE'):
            state = deepcopy(new)
            state['terms'][key].append({})
            with self.assertRaises(ValueError):
                check(state=state)
        for key in ('abbreviations','combined_registrations','registrations'):
            with self.assertRaises(ValueError):
                check(record=dict(audit,**{key:{}}))
        state = deepcopy(new)
        state['constant_rows'][:2] = state['constant_rows'][1::-1]
        with self.assertRaises(ValueError):
            check(state=state)
        for name in ('source_fittedGraphKit','source_generatedRecursorHistory'):
            middle = deepcopy(old)
            middle['constants'][name] = BOOL
            with self.assertRaisesRegex(ValueError,'provider boundary'):
                check(middle=middle)


if __name__ == '__main__':
    unittest.main()
