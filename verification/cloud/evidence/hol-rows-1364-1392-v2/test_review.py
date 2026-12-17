"""Independent offline checks, including a full synthetic byte pipeline trace."""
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
previous = r.previous
p,s,m = r.p,r.s,r.math
with chdir(r.CLOUD.parents[1]):
    import hol_knot_bytes_retry as driver
    from test_hol_knot_bytes_retry import templates
    from test_hol_knot_bytes_stream import complete
from hol_stage2_inductives import _all, _app, _eq, _fun
from hol_stage2_linux_audit_v1 import _alpha


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decoder = r.history.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.monitor,cls.driver_pin,cls.terms,cls.nested = r.checker_pins()
        cls.upstream = p.d.read(s.pin_path(previous),s.UPSTREAM)
        cls.old,cls.new,cls.plan,cls.trace,cls.prior,cls.units = complete()
        plan,cls.files,units,cls.opens,cls.block = s.recipe(previous,cls.prior,cls.terms)
        if (plan,units) != (cls.plan,cls.units):
            raise ValueError('source discrepancy with synthetic trace')
        cls.original = {n.lower()+'.ml':cls.files[n.lower()+'.ml'] for n in cls.units[1:-2]}
        cls.audit = json.loads(p.encoded(driver.segment.audit_records(cls.old,cls.new,plan,cls.trace,cls.prior,units)))
        cls.types = cls.audit['registrations']['new_types']
        cls.output = list(r.observer_rows(iter('\t'.join(row) for row in cls.trace),
                          [row[3:] for row in cls.trace[:3]],cls.prior,units))

    def test_retry_chain(self):
        self.assertEqual(r.BUILD.name,'hol-rows-1364-1392-v2')
        self.assertEqual(r.previous.BUILD.name,'hol-rows-1351-1363-v2')
        self.assertEqual(r.previous.DRIVER.name,'hol_knot_scan_retry.py')
        self.assertEqual(r.history.PRIOR.name,'hol-rows-716-1001-v3')
        self.assertEqual(self.decoder.DRIVER.name,'hol_knot_decoder_retry.py')
        self.assertEqual(self.decoder.controls.V2_OBSERVER_SHA,p.d.OBSERVER_SHA)
        self.assertEqual(r.history.h.OBSERVER_SHA,p.h.OBSERVER_SHA)
        with patch.object(r,'REV1363','0'*64),self.assertRaisesRegex(ValueError,'different driver pins'):
            r.checker_pins()

    def test_static(self):
        actual = s.fixture(previous,self.terms)
        preview = driver.static_preview()
        self.assertEqual({k:actual[k] for k in preview},preview)
        self.assertEqual(actual['upstream_sha256'],s.UPSTREAM)
        self.assertEqual(actual['expected_commands'],12)
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual((plan,units,opens),(self.plan,self.units,self.opens))
        self.assertEqual({k:self.files[k] for k in files},files)
        self.assertEqual(driver.segment.continuation(plan,units),self.block)
        jobs = driver.common.schedule(r.BUILD,templates(),units,opens,driver.scan,driver.segment)
        self.assertEqual([(j['label'],j['command'],set(j['outputs'])) for j in jobs],
                         r.schedule(dict(commands=templates()),units,opens))

    def test_source(self):
        for prior in (self.prior[::-1],self.prior[1:],self.prior+self.units[:1]):
            with self.assertRaises(ValueError):
                s.prerequisites(previous,prior,p.d.archive())
        for name in self.original:
            with self.subTest(name=name),self.assertRaises(ValueError):
                s.source_review(previous,self.plan,{**self.original,name:self.original[name]+b' '})
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_type_witnesses','ordered_sources'):
            plan = dict(self.plan,**{key:self.plan[key][::-1]})
            with self.assertRaises(ValueError):
                s.source_review(previous,plan,self.original)
        with self.assertRaises(ValueError):
            s.observer(previous,self.plan,dict(self.terms,**{
                'hol_knot_bytes_prepared.py':self.terms['hol_knot_bytes_prepared.py'].replace(b'close_prepared',b'bad')}))
        with self.assertRaises(ValueError):
            s.continuation(previous,self.units[::-1])

    def check_trace(self,events,audit=None):
        checked = dict(exports=213,declarations=62,new_types=self.types,renamings=len(self.audit['renamings']))
        return m.mathematical_review(previous,s,self.nested,self.old,self.new,self.plan,
                                     self.audit if audit is None else audit,checked,deque(events),self.upstream)

    def test_typed_trace(self):
        result = self.check_trace(self.output)
        self.assertEqual(result['bodies'],dict(new_definition=47,new_recursive_definition=17))
        self.assertEqual(len(result['constructor_links']),7)
        self.assertEqual(len(result['auxiliary_witness_sha256']),6)
        self.assertEqual(result['prepared_closures_sha256'],p.digest(p.encoded(self.audit['prepared_closures'])))
        self.assertEqual(result['hoist'],self.audit['hoist'])
        self.assertEqual(result['prelude'],self.audit['prelude'])
        for tag in ('BYTES_PREPARED','HBYTES_GENERATED','HBYTES_QUOTED','BYTES_REPARSE',
                    'BYTES_EXPORT','BYTES_DECLARATION','BYTES_HEAD','BYTES_WITNESS'):
            bad = deepcopy(self.output)
            event = next(x for x in bad if x[0] == tag)
            event[-1] = '00'
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                self.check_trace(bad)
        for key in ('prelude','hoist','prepared_closures','registrations','renamings','witnesses','abbreviations'):
            with self.assertRaises(ValueError):
                self.check_trace(self.output,{**self.audit,key:{}})
        with self.assertRaises(ValueError):
            self.check_trace(self.output+[self.output[-1]])

    def test_prelude(self):
        generated,parsed = self.output[:2]
        rows = [t for t in self.new['terms']['DEFINITION'][:78]
                if t['alpha'][1][2][1] in (m.CHUNKS,m.LINES)]
        def check(rows=rows,upstream=self.upstream):
            from hol_stage2_linux_audit_v1 import _term
            a,b = [_term(raw,self.new['types'],self.new['constants'],0) for raw in parsed[-2:]]
            return m.prelude(s,self.new,upstream,rows,generated[-1],a,b)
        self.assertEqual(check(),self.audit['prelude'])
        with self.assertRaises(ValueError):
            check(upstream=b'x'+self.upstream[1:])
        with self.assertRaises(ValueError):
            check(rows[::-1])
        chunk,line = rows
        tree = line['alpha']
        with self.assertRaises(ValueError):
            check([chunk,dict(line,alpha=(*tree[:2],('c','NIL',m.TABLE)))])
        text = self.original[s.PRELUDE.lower()+'.ml'].decode()
        with self.assertRaises(ValueError):
            s.prelude_source(previous,text,self.upstream[:-1],self.plan['prelude_bindings'])
        with self.assertRaises(ValueError):
            s.prelude_source(previous,text.replace('APPEND','REVERSE'),self.upstream,self.plan['prelude_bindings'])

    def test_hoist(self):
        for row in self.plan['ordered_sources']:
            i = row['order']
            if i not in s.STAGED:
                continue
            text = self.original[row['unit'].lower()+'.ml']
            with self.assertRaises(ValueError):
                s.stage(previous,i,text)
            original = text.replace(s.NEW.encode(),s.OLD.encode())
            self.assertEqual(s.stage(previous,i,original),text)
            with self.assertRaises(ValueError):
                s.stage(previous,i,original+b' ')
        constants = self.new['constants']
        for state in ({**constants,s.OLD:constants[s.NEW]}, {**constants,s.NEW:constants[s.OLD]}):
            with self.assertRaises(ValueError):
                m.hoist(s,self.old,{**self.new,'constants':state},{})

    def test_primitives(self):
        proofs = {n:self.audit['witnesses'][n] for n in self.plan['expected_type_witnesses']}
        bindings = {e['name']:e['head'] for e in self.plan['expected_exact_declaration_bindings']+self.plan['prelude_bindings']}
        heads = [bindings[k] for row in self.plan['ordered_sources'] for k in row['declaration_bindings']]
        def check(state):
            return m.registrations(previous,s,self.nested,self.old,state,self.plan,proofs,heads)
        self.assertEqual(check(self.new)[0]['new_constants'],84)
        for field in ('type_rows','constant_rows'):
            rows = self.new[field]
            with self.assertRaises(ValueError):
                check({**self.new,field:[rows[1],rows[0],*rows[2:]]})
        for field in ('AXIOM','REWRITE','DEFINITION'):
            terms = self.new['terms']
            with self.assertRaises(ValueError):
                check(dict(self.new,terms={**terms,field:[*terms[field],{}]}))
        defs = self.new['terms']['DEFINITION']
        for i,row in enumerate(defs[:78]):
            tree = row['alpha']
            if tree[1][2][1] in heads:
                continue
            bad = [*defs[:i],dict(row,alpha=(*tree[:2],tree[1][2])),*defs[i+1:]]
            with self.subTest(i=i),self.assertRaises(ValueError):
                check(dict(self.new,terms=dict(self.new['terms'],DEFINITION=bad)))

    def test_accessors(self):
        vars = [('v',name,t) for name,t in zip(('ds','n','moved'),m.FIELDS,strict=True)]
        pack = _app(('c','SourcePrepared',_fun(*m.FIELDS,m.PREP)),*vars)
        for name,(head,index,order) in m.ACCESSORS.items():
            schema = _fun(m.PREP,m.FIELDS[index])
            def make(k):
                return _eq(m.FIELDS[index],_app((k,head,schema),pack),vars[index])
            def terms(seq):
                raw = list(map(make,('v','c')))
                return list(map(_alpha,raw+[_all([vars[i] for i in seq],x) for x in raw]))
            self.assertEqual(m.prepared(name,head,schema,*terms(order)),[vars[i][1] for i in order])
            with self.assertRaises(ValueError):
                m.prepared(name,head,schema,*terms(order[::-1]))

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
                                                RESULT1363='c'*64,REV1363='d'*64))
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
            loaded = ['Sample_'+str(i) for i in range(1396)]+s.PREVIOUS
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
                    self.assertEqual(str(prior/name) in expected,i>=1383)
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
            common = dict(first=1364,last=1392,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**common,commands=12,sources=29,registered_units=1858,exports=213,
                           declarations=62,new_types=self.types,new_constants=84,new_definitions=78,
                           type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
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
        self.assertEqual(set(driver.PROTOCOL),set((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_')))
        def events(lines):
            return r.protocol(BytesIO(('\n'.join(lines)+'\n').encode()))
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN',
                  *['\t'.join([k,previous.s.TERMINAL,*fields]) for k,_,*fields in self.trace[:4]],
                  'CLOUD_STAGE2_STATE_END\tSCAN\t3\t3169\t34\t93\t3349']
        rows = ['\t'.join(row) for row in self.trace]
        stream = events([*before,'BYTES_BEGIN',*rows])
        state,names = r.boundary(events(before),stream)
        self.assertEqual(state,[before[-1]])
        def check(stream):
            return r.observer_rows(stream,names,self.prior,self.units)
        self.assertEqual(list(check(stream)),self.output)
        for bad in (before[:-1],before+['trailing'],before+['BYTES_BEGIN'],before+['SCAN_REGISTER'],
                    before+['CLOUD_STAGE2_STATE_END\tDECODER\t0'],['Exception: failed']+before):
            with self.subTest(last=bad[-1]),self.assertRaises(ValueError):
                altered = events(bad+['BYTES_BEGIN',*rows])
                r.boundary(events(before),altered)
                check(altered)
        for tag in ('BYTES_LOADING','HABS_END','BYTES_UNITS','BYTES_END','BYTES_COMPLETE'):
            idx = next(i for i,r0 in enumerate(self.trace) if r0[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                check(iter(rows[:idx]+rows[idx+1:]))
        with self.assertRaises(ValueError):
            check(iter(rows[:2]+[rows[2]+'00']+rows[3:]))

    def test_control_pins(self):
        monitor,pin,_,_ = r.checker_pins()
        self.assertEqual(pin,p.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'REV1363',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins()
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'reviewer'):
            r.prior_checker()

    def test_summary_and_lineage(self):
        with ExitStack() as stack:
            for pair,last in (((self.decoder,driver.previous.previous.previous.previous,driver.previous.previous.previous.previous.base),715),
                              ((r.history,driver.previous.previous.previous),1001),
                              ((previous.previous,driver.previous.previous),1128),
                              ((previous,driver.previous),1350),((r,driver),1363)):
                for module in pair:
                    stack.enter_context(patch.multiple(module,**{'RESULT'+str(last):'a'*64,'REV'+str(last):'b'*64}))
            keys,args = r.lineage(self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1363))
            self.assertEqual(len(keys),21)
        summary = dict(first=1364,last=1392,sources=29,commands=12,registered_units=1858,
                    exports=213,declarations=62,new_types=self.types,new_constants=84,new_definitions=78,
                    type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
                    result_sha256='a'*64,audit_sha256='b'*64,runtime_log_sha256='c'*64,
                    full_port_complete=False,proof_acceptance=False,**keys,**driver.summary())
        r.check_summary(summary,keys)
        for k,v in [('new_types',{}),('type_witnesses',0),('inductive_relations',p.HEADS[::-1]),
                    ('relation_witnesses',11),('statements_changed',False),('source_changes',3),
                    ('generated_bindings',0),('renamed_quotations',False),
                    ('registered_units',1810),('deferred_orders',[603]),('new_definitions',187),
                    ('new_constants',192),('first',1363),('extra',1),('knot1363_review_sha256','1'*64)]:
            with self.subTest(key=k),self.assertRaises(ValueError):
                r.check_summary({**summary,k:v},keys)


if __name__ == '__main__':
    unittest.main()
