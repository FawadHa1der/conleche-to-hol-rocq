"""Independent offline checks, including a full synthetic frontend trace."""
from collections import deque
from contextlib import chdir, ExitStack
from copy import deepcopy
from io import BytesIO
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r
p,s,m = r.p,r.s,r.math
with chdir(r.CLOUD.parents[1]):
    import hol_knot_scan_retry as driver
    from test_hol_knot_scan_retry import templates
    from test_hol_knot_scan_stream import complete
from hol_stage2_inductives import _all, _app, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decoder = r.history.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.monitor,cls.driver_pin,cls.terms,cls.nested = r.checker_pins()
        cls.old,cls.new,cls.plan,cls.trace,cls.prior,cls.units = complete()
        plan,cls.files,units,cls.opens,cls.block = s.recipe(p,cls.prior,cls.terms)
        if (plan,units) != (cls.plan,cls.units):
            raise ValueError('source discrepancy with synthetic trace')
        cls.original = {n.lower()+'.ml':cls.files[n.lower()+'.ml'] for n in cls.units[:-2]}
        cls.audit = json.loads(p.encoded(driver.scan.audit_records(cls.old,cls.new,plan,cls.trace,cls.prior,units)))
        cls.types = cls.audit['registrations']['new_types']
        cls.output = list(r.observer_rows(iter('\t'.join(row) for row in cls.trace),
                          [row[3:] for row in cls.trace[:3]],cls.prior,units))

    def test_retry_chain(self):
        self.assertEqual(r.BUILD.name,'hol-rows-1351-1363-v2')
        self.assertEqual(r.previous.BUILD.name,'hol-rows-1129-1350-v2')
        self.assertEqual(r.previous.DRIVER.name,'hol_knot_split_retry.py')
        self.assertEqual(r.history.PRIOR.name,'hol-rows-716-1001-v3')
        self.assertEqual(self.decoder.DRIVER.name,'hol_knot_decoder_retry.py')
        self.assertEqual(self.decoder.controls.V2_OBSERVER_SHA,p.d.OBSERVER_SHA)
        self.assertEqual(r.history.h.OBSERVER_SHA,p.h.OBSERVER_SHA)
        with patch.object(r,'REV1350','0'*64),self.assertRaisesRegex(ValueError,'different driver pins'):
            r.checker_pins()

    def test_static(self):
        actual = s.fixture(p,self.terms)
        preview = driver.static_preview()
        self.assertEqual({k:actual[k] for k in preview},preview)
        self.assertEqual(len(actual['direct_proofs']),22)
        self.assertEqual(actual['expected_commands'],10)
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual((plan,units,opens),(self.plan,self.units,self.opens))
        self.assertEqual({k:self.files[k] for k in files},files)
        self.assertEqual(driver.scan.continuation(plan,units),self.block)
        jobs = driver.common.schedule(r.BUILD,templates(),units,opens,driver.split,driver.scan)
        self.assertEqual([(j['label'],j['command'],set(j['outputs'])) for j in jobs],
                         r.schedule(dict(commands=templates()),units,opens))

    def test_source(self):
        for prior in (self.prior[::-1],self.prior[1:],self.prior+self.units[:1]):
            with self.assertRaises(ValueError):
                s.prerequisites(p,prior,p.d.archive())
        for name in self.original:
            with self.subTest(name=name),self.assertRaises(ValueError):
                s.source_review(p,self.plan,{**self.original,name:self.original[name]+b' '})
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_type_witnesses','ordered_sources'):
            plan = dict(self.plan,**{key:self.plan[key][::-1]})
            with self.assertRaises(ValueError):
                s.source_review(p,plan,self.original)
        with self.assertRaises(ValueError):
            s.observer(p,self.plan,(self.terms[0].replace(b'type_match',b'wrong_match'),self.terms[1]))
        with self.assertRaises(ValueError):
            s.continuation(p,self.units[::-1])

    def check_trace(self,events,audit=None):
        checked = dict(exports=82,declarations=208,new_types=self.types,renamings=len(self.audit['renamings']))
        return m.mathematical_review(p,s,self.nested,self.old,self.new,self.plan,
                                     self.audit if audit is None else audit,checked,deque(events))

    def test_typed_trace(self):
        result = self.check_trace(self.output)
        self.assertEqual(result['bodies'],dict(new_definition=174,new_recursive_definition=34))
        self.assertEqual(len(result['constructor_links']),23)
        self.assertEqual(len(result['auxiliary_witness_sha256']),12)
        self.assertEqual(list(result['paired_definitions']),list(driver.scan.terms.PAIRED))
        for tag in ('SCAN_SORTED','SCAN_REPARSE','SCAN_EXPORT','SCAN_DECLARATION','SCAN_HEAD','SCAN_WITNESS'):
            bad = deepcopy(self.output)
            event = next(x for x in bad if x[0] == tag)
            event[-1] = '00'
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                self.check_trace(bad)
        for key in ('sorted_closure','registrations','renamings','witnesses','abbreviations'):
            with self.assertRaises(ValueError):
                self.check_trace(self.output,{**self.audit,key:{}})
        with self.assertRaises(ValueError):
            self.check_trace(self.output+[self.output[-1]])

    def test_canonical_block(self):
        from test_hol_knot_scan_value import fixture
        def fingerprint(index):
            _,state,names = fixture(index)
            return m.canonical_scan_value(p,state,names)
        expected = fingerprint(10000)
        self.assertEqual(expected,fingerprint(500000))
        self.assertEqual(expected,m.canonical_scan_value(p,self.new,self.audit['witnesses']))
        # Exchanging generated constructors or changing witness ownership
        # changes the digest even with a fresh set of suffixes.
        state = deepcopy(self.new)
        rows = state['constant_rows']
        i = next(j for j,(name,_) in enumerate(rows) if name == 'ScanNat')
        rows[i+1],rows[i+2] = rows[i+2],rows[i+1]
        self.assertNotEqual(expected,m.canonical_scan_value(p,state,self.audit['witnesses']))
        a,b = self.nested.WITNESSES
        bad = self.audit['witnesses'].copy()
        bad[a],bad[b] = bad[b],bad[a]
        self.assertNotEqual(expected,m.canonical_scan_value(p,self.new,bad))

    def test_primitives(self):
        proofs = {n:self.audit['witnesses'][n] for n in self.plan['expected_type_witnesses']}
        heads = [e['head'] for e in self.plan['expected_exact_declaration_bindings']]
        def check(state):
            return m.registrations(s,self.nested,self.old,state,self.plan,proofs,heads)
        self.assertEqual(check(self.new)[0]['new_constants'],280)
        for field in ('type_rows','constant_rows'):
            rows = self.new[field]
            with self.assertRaises(ValueError):
                check({**self.new,field:[rows[1],rows[0],*rows[2:]]})
        for field in ('AXIOM','REWRITE','DEFINITION'):
            terms = self.new['terms']
            with self.assertRaises(ValueError):
                check(dict(self.new,terms={**terms,field:[*terms[field],{}]}))
        defs = self.new['terms']['DEFINITION']
        for i,row in enumerate(defs[:262]):
            tree = row['alpha']
            if tree[1][2][1] in heads:
                continue
            bad = [*defs[:i],dict(row,alpha=(*tree[:2],tree[1][2])),*defs[i+1:]]
            with self.subTest(i=i),self.assertRaises(ValueError):
                check(dict(self.new,terms=dict(self.new['terms'],DEFINITION=bad)))

    def test_sorted_relation(self):
        name = m.SORTED
        e, = [entry for entry in self.plan['expected_exact_declaration_bindings'] if entry['name'] == name]
        source,target = ('var','?90'),('var','?94')
        schema = m.sorted_clauses(target,'c',True)[0]
        indexes = [(source,'v',False),(target,'c',False),(source,'v',True),
                   (source,'c',True),(target,'c',True)]
        terms = [_alpha(m.sorted_clauses(*args)[1]) for args in indexes]
        mapping = {'?90':'?94'}
        m.check_sorted(e,schema,*terms,mapping)
        for i,(t,k,closed) in enumerate(indexes):
            altered = list(terms)
            altered[i] = _alpha(m.sorted_clauses(t,k,not closed)[1])
            with self.subTest(i=i),self.assertRaises(ValueError):
                m.check_sorted(e,schema,*altered,mapping)
        bad = m.sorted_clauses(BOOL,'c',True)[0]
        with self.assertRaises(ValueError):
            m.check_sorted(e,bad,*terms,mapping)
        with self.assertRaises(ValueError):
            m.check_sorted(e,schema,*terms,{'?90':'?95'})

    def test_renaming(self):
        def pair(x,y):
            return _type('prod',('var',x),('var',y))
        source = pair('?1','?2')
        self.assertEqual(m.reparse(source,pair('?8','?9')),{'?1':'?8','?2':'?9'})
        for bad in (pair('?2','?1'),pair('?1','?7'),pair('?8','?8'),pair('?8','A'),pair('A','B')):
            with self.assertRaises(ValueError):
                m.reparse(source,bad)
        with self.assertRaises(ValueError):
            m.reparse(pair('?1','?1'),pair('?3','?4'))

    def test_tuple_scope(self):
        # Under an inner binder, the first element of the first triple and
        # final element of the second must have different projection paths.
        n = m.NUM
        key,nn = _nested('prod',n,n,n),_type('prod',n,n)
        schema = _fun(key,key,BOOL)
        fn = ('c','source_hKeyLt',schema)
        vs = [('v',x,n) for x in 'askbtl']
        def triple(x,y,z):
            return _app(('c',',',_fun(n,nn,key)),x,_app(('c',',',_fun(n,n,nn)),y,z))
        z = ('v','z',n)
        def equation(params):
            lhs = _app(fn,triple(*params[:3]),triple(*params[3:]))
            return _alpha(_all(vs,_eq(BOOL,lhs,_all([z],_eq(n,vs[0],vs[5])))))
        x,y = ('v','x',key),('v','y',key)
        a = _app(('c','FST',_fun(key,n)),x)
        last = _app(('c','SND',_fun(nn,n)),_app(('c','SND',_fun(key,nn)),y))
        expected = _alpha(('l',x,('l',y,_all([z],_eq(n,a,last)))))
        self.assertEqual(m.paired(fn[1],equation(vs),schema,(3,3)),expected)
        with self.assertRaises(ValueError):
            m.paired(fn[1],equation([vs[1],*vs[1:]]),schema,(3,3))

    def test_command_inventory(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import Mock
        base = None if r.HERE.parent.name == 'evidence' else r.HERE
        with TemporaryDirectory(dir=base) as directory,ExitStack() as stack:
            prior,build,folder,here = [Path(directory).resolve()/n for n in ('old','new','records','current')]
            for path in (prior,build,folder,here):
                path.mkdir()
            for leaf in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
                (folder/leaf).write_bytes(leaf.encode())
            driver_pin = self.driver_pin
            stack.enter_context(patch.multiple(r,PRIOR=prior,BUILD=build,FOLDER=folder,HERE=here,
                                                OLD=folder/'component-review.json',
                                                RESULT1350='c'*64,REV1350='d'*64))
            old = {}
            driver.previous.controls(old)
            arith = p.ARITH_BASE.lower()+'.ml'
            old[str(r.CLOUD/arith)] = old[str(prior/arith)] = p.BASE_ARITH_PIN
            old[str(p.ARITHMETIC)] = old[str(prior/p.ARITHMETIC.name)] = p.ARITH_PIN
            rows = p.d.archive()
            for i,pin in p.STAGED.items():
                row = rows[i-1]
                path = p.d.catalog.base.local(row['host_source'])
                old[str(path)] = row['host_source_sha256']
                old[str(prior/path.name)] = pin
            old[str(prior/self.decoder.ext.BOOT)] = 'previous bootstrap'
            old[str(prior/'knot-plan.json')] = 'previous plan'
            loaded = ['Sample_'+str(i) for i in range(1381)]+s.PREVIOUS
            for u in loaded:
                for ext in ('.cmi','.cmo'):
                    name = u.lower()+ext
                    old[str(prior/name)] = name
            saved = dict(review_sha256='5'*64,runtime_log_sha256='6'*64)
            previous = dict(commands=templates(),baseline_units=['Unit_'+str(i) for i in range(428)],
                            loaded_units=loaded,inputs=old,audit_sha256='e'*64,stage3_review_sha256='f'*64)
            files = dict(self.files,**{self.decoder.ext.BOOT:b'synthetic bootstrap'})
            for name,data in files.items():
                (build/name).write_bytes(data)
            def inventory():
                return r.inventory(self.decoder,self.lfp,previous,prior/'command.log',
                                   saved,self.plan,files,driver_pin)
            expected = inventory()
            for path in r.previous.PINS:
                with patch.dict(old,{str(path):'0'*64}),self.subTest(path=path),self.assertRaises(ValueError):
                    inventory()
                with patch.dict(old),self.subTest(missing=path),self.assertRaises(ValueError):
                    old.pop(str(path))
                    inventory()
            bound = {}
            driver.selection(self.prior,bound)
            self.assertTrue(bound.items() <= expected.items())
            for i,u in enumerate(loaded):
                for ext in ('.cmi','.cmo'):
                    name = u.lower()+ext
                    self.assertEqual(expected[str(build/name)],name)
                    self.assertEqual(str(prior/name) in expected,i>=1158)
            with patch.dict(old,{str(prior/arith):'wrong'}),self.assertRaisesRegex(ValueError,'arithmetic'):
                inventory()
            jobs = r.schedule(previous,self.units,self.opens)
            commands,inputs = [],expected.copy()
            for label,args,outs in jobs:
                outputs = {k:'3'*64 for k in outs}
                commands.append(dict(label=label,command=args,outputs=outputs,runner_sha256=self.decoder.PARALLEL_SHA))
                inputs.update(outputs)
            def save(path,data):
                path.write_bytes(p.encoded(data))
                return p.digest(path.read_bytes())
            origins,args = r.lineage(self.decoder,self.irun,self.lfp)
            common = dict(first=1351,last=1363,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**common,commands=10,sources=13,registered_units=1826,exports=82,
                           declarations=208,new_types=self.types,new_constants=280,new_definitions=262,
                           type_witnesses=12,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
                           runtime_log_sha256='1'*64,**driver.summary())
            monitor = Mock(DRIVER='verification/cloud/'+r.DRIVER.name)
            monitor.verify.side_effect = lambda argv:dict(wait_status=0,exit_code=0,signal=None,
                                                          result_sha256=summary['result_sha256'])
            stack.enter_context(patch.object(self.lfp,'receipts',return_value=build/'synthetic.log'))
            def verify():
                summary['result_sha256'] = save(build/'knot-result.json',result)
                save(here/'checked-replay.json',summary)
                return r.verify_evidence(self.decoder,self.lfp,monitor,previous,files,self.units,jobs,
                                         expected.copy(),origins,args)
            self.assertEqual(verify()[:3],(summary,result,self.audit))
            with patch.dict(commands[1],runner_sha256='2'*64),self.assertRaisesRegex(ValueError,'wrong command'):
                verify()
            with patch.dict(inputs,extra='6'*64),self.assertRaisesRegex(ValueError,'input/output'):
                verify()
            (build/'extra.cmi').write_bytes(b'unknown')
            with self.assertRaisesRegex(ValueError,'unlisted staged'):
                verify()

    def test_protocol(self):
        self.assertEqual(set(driver.PROTOCOL),set((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_')))
        def events(lines):
            return r.protocol(BytesIO(('\n'.join(lines)+'\n').encode()))
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN',
                  *['\t'.join([k,p.TERMINAL,*fields]) for k,_,*fields in self.trace[:4]],
                  'CLOUD_STAGE2_STATE_END\tSPLIT\t3\t2907\t34\t84\t3069']
        rows = ['\t'.join(row) for row in self.trace]
        stream = events([*before,'SCAN_BEGIN',*rows])
        state,names = r.boundary(events(before),stream)
        self.assertEqual(state,[before[-1]])
        def check(stream):
            return r.observer_rows(stream,names,self.prior,self.units)
        self.assertEqual(list(check(stream)),self.output)
        for bad in (before[:-1],before+['trailing'],before+['SCAN_BEGIN'],before+['SPLIT_REGISTER'],
                    before+['CLOUD_STAGE2_STATE_END\tDECODER\t0'],['Exception: failed']+before):
            with self.subTest(last=bad[-1]),self.assertRaises(ValueError):
                altered = events(bad+['SCAN_BEGIN',*rows])
                r.boundary(events(before),altered)
                check(altered)
        for tag in ('SCAN_LOADING','HABS_END','SCAN_UNITS','SCAN_END','SCAN_COMPLETE'):
            idx = next(i for i,r0 in enumerate(self.trace) if r0[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                check(iter(rows[:idx]+rows[idx+1:]))
        with self.assertRaises(ValueError):
            check(iter(rows[:2]+[rows[2]+'00']+rows[3:]))

    def test_control_pins(self):
        monitor,pin,_,_ = r.checker_pins()
        self.assertEqual(pin,p.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'REV1350',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins()
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'reviewer'):
            r.prior_checker()

    def test_summary_and_lineage(self):
        with ExitStack() as stack:
            for pair,last in (((self.decoder,driver.previous.previous.previous,driver.previous.previous.previous.base),715),
                              ((r.history,driver.previous.previous),1001),
                              ((r.previous,driver.previous),1128),((r,driver),1350)):
                for module in pair:
                    stack.enter_context(patch.multiple(module,**{'RESULT'+str(last):'a'*64,'REV'+str(last):'b'*64}))
            keys,args = r.lineage(self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1350))
            self.assertEqual(len(keys),19)
        summary = dict(first=1351,last=1363,sources=13,commands=10,registered_units=1826,
                    exports=82,declarations=208,new_types=self.types,new_constants=280,new_definitions=262,
                    type_witnesses=12,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
                    result_sha256='a'*64,audit_sha256='b'*64,runtime_log_sha256='c'*64,
                    full_port_complete=False,proof_acceptance=False,**keys,**driver.summary())
        r.check_summary(summary,keys)
        for k,v in [('new_types',{}),('type_witnesses',0),('inductive_relations',p.HEADS[::-1]),
                    ('relation_witnesses',11),('statements_changed',False),('source_changes',3),
                    ('registered_units',1810),('deferred_orders',[603]),('new_definitions',187),
                    ('new_constants',192),('first',1350),('extra',1),('knot1350_review_sha256','1'*64)]:
            with self.subTest(key=k),self.assertRaises(ValueError):
                r.check_summary({**summary,k:v},keys)


if __name__ == '__main__':
    unittest.main()
