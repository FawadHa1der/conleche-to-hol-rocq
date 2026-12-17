"""Independent offline checks, including a full synthetic committed relation trace."""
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
    import hol_knot_committed_retry as driver
    from test_hol_knot_committed_retry import templates
    from test_hol_committed_fixture import complete
from hol_knot_types import _definitions
from hol_stage2_linux_audit_v1 import _term


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decoder = r.history.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.monitor,cls.driver_pin,cls.terms,cls.nested = r.checker_pins()
        cls.old,cls.new,cls.diag,cls.trace,cls.prior,cls.units = complete()
        cls.plan,cls.files,units,cls.opens,cls.block = s.recipe(previous,cls.prior,cls.terms)
        plan,files,diag_units,opens,block = s.recipe(previous,cls.prior,cls.terms,True)
        if (plan,diag_units,opens,block) != (cls.diag,cls.units,cls.opens,cls.block) or units != cls.units:
            raise ValueError('source discrepancy with synthetic trace')
        cls.original = {n.lower()+'.ml':cls.files[n.lower()+'.ml'] for n in cls.units[:-2]}
        cls.audit = json.loads(p.encoded(driver.segment.audit_records(cls.old,cls.new,plan,cls.trace,cls.prior,units)))
        cls.types = cls.audit['registrations']['new_types']
        cls.output = list(r.observer_rows(iter('\t'.join(row) for row in cls.trace),
                          [tuple(row[3:]) for row in cls.trace[:3]],cls.prior,units))

    def test_static(self):
        actual = s.fixture(previous,self.terms)
        preview = driver.static_preview()
        self.assertEqual({k:actual[k] for k in preview},preview)
        self.assertTrue(actual['diagnostic_normalization'])
        self.assertEqual(actual['expected_commands'],7)
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual((plan,units,opens),(self.plan,self.units,self.opens))
        self.assertEqual({k:self.files[k] for k in files},files)
        self.assertEqual(driver.segment.continuation(plan,units),self.block)
        jobs = driver.common.schedule(r.BUILD,templates(),units,opens,driver.byte,driver.segment)
        self.assertEqual([(j['label'],j['command'],set(j['outputs'])) for j in jobs],
                         r.schedule(dict(commands=templates()),units,opens))

    def test_source(self):
        for prior in (self.prior[::-1],self.prior[1:],self.prior+self.units[:1]):
            with self.assertRaises(ValueError):
                s.prerequisites(previous,prior,p.d.archive())
        for name in self.original:
            with self.subTest(name=name),self.assertRaises(ValueError):
                s.source_review(previous,self.plan,{**self.original,name:self.original[name]+b' '},self.terms)
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_type_witnesses','ordered_sources'):
            plan = dict(self.plan,**{key:self.plan[key][::-1]})
            with self.assertRaises(ValueError):
                s.source_review(previous,plan,self.original,self.terms)
        with self.assertRaises(ValueError):
            s.observer(previous,self.plan,dict(self.terms,**{
                'hol_knot_scan_terms.py':self.terms['hol_knot_scan_terms.py'].replace(b'type_match',b'bad')}))
        with self.assertRaises(ValueError):
            s.continuation(previous,self.units[::-1])

    def check_trace(self,events,audit=None):
        checked = dict(registered_body_sha256=s.BODY_SHA,exports=99,declarations=82,new_types=self.types,renamings=len(self.audit['renamings']))
        return m.mathematical_review(previous,s,self.nested,self.old,self.new,self.diag,
                                     self.audit if audit is None else audit,checked,deque(events))

    def test_typed_trace(self):
        result = self.check_trace(self.output)
        self.assertEqual(result['bodies'],dict(new_definition=66,new_recursive_definition=16))
        self.assertEqual(len(result['constructor_links']),16)
        self.assertEqual(len(result['auxiliary_witness_sha256']),13)
        self.assertEqual(result['relation_sha256'],p.digest(p.encoded(self.audit['relation'])))
        self.assertEqual(result['registered_witnesses'],s.EXPANDED)
        for tag in ('COMMITTED_REGISTER','COMMITTED_RULES','COMMITTED_REPARSE','COMMITTED_EXPORT',
                    'COMMITTED_DECLARATION','COMMITTED_HEAD','COMMITTED_WITNESS'):
            bad = deepcopy(self.output)
            event = next(x for x in bad if x[0] == tag)
            event[-1] = '00'
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                self.check_trace(bad)
        for key in ('relation','registered_body_sha256','auxiliary_witnesses','diagnostic_normalization','registrations','renamings','witnesses','abbreviations'):
            with self.assertRaises(ValueError):
                self.check_trace(self.output,{**self.audit,key:{}})
        with self.assertRaises(ValueError):
            self.check_trace(self.output+[self.output[-1]])

    def test_variant(self):
        actual = s.fixture(previous,self.terms,True)
        self.assertTrue(actual['diagnostic_normalization'])
        self.assertNotEqual(actual['plan_sha256'],s.PLAN_SHA[False])
        self.assertNotEqual(actual['observer_sha256'],s.OBSERVER_SHA[False])
        plain = self.original[s.TRACE.lower()+'.ml']
        with self.assertRaises(ValueError):
            s.stage(previous,s.FIRST,plain,True,self.terms)
        with self.assertRaises(ValueError):
            s.source_review(previous,dict(self.diag,committed_normalization=False),self.original,self.terms)
        with self.assertRaises(ValueError):
            s.recipe(previous,self.prior,self.terms,1)
        with self.assertRaises(ValueError):
            s.recipe(previous,self.prior,{**self.terms,'hol_committed_normalization.py':b"AFTER=b'wrong'"},True)

    def test_published_fixes(self):
        original = p.d.catalog.base.local(p.d.archive()[s.FIRST]['host_source']).read_bytes()
        staged = self.original[s.PUBLICATION.lower()+'.ml']
        self.assertEqual(s.publication(previous,original),staged)
        self.assertEqual(original.split(bytes([96]))[1::2],staged.split(bytes([96]))[1::2])
        self.assertEqual(len(s.SITES),4)
        for key in s.SITES:
            sites = s.SITES.copy()
            del sites[key]
            with self.subTest(key=key),patch.object(s,'SITES',sites),self.assertRaises(ValueError):
                s.publication(previous,original)
        with self.assertRaises(ValueError):
            s.recipe(previous,self.prior,self.terms,False)
        with self.assertRaises(ValueError):
            s.publication(previous,staged)

    def test_body(self):
        for key in m.OPS:
            for state in (self.old,self.new):
                with self.subTest(op=key),patch.dict(state['constants'],{key:m.BOOL}),self.assertRaises(ValueError):
                    self.check_trace(self.output)
        with patch.dict(self.audit['registrations'],registered_body_sha256='f'*64),self.assertRaises(ValueError):
            self.check_trace(self.output)
        with patch.object(s,'BODY_SHA','e'*64),self.assertRaisesRegex(ValueError,'registered body'):
            self.check_trace(self.output)
        with self.assertRaises(ValueError):
            self.check_trace([['COMMITTED_REGISTER',s.TRACE,*[self.audit['auxiliary_witnesses'][k]
                             for k in s.NAMES]],*self.output[1:]])

    def test_induction(self):
        def alpha(raw):
            return _term(raw,self.new['types'],self.new['constants'],0)['alpha']
        proofs = self.audit['auxiliary_witnesses']
        surface = [alpha(record['actual']['hex']) for record in self.audit['exports'] if record['name'] in s.SURFACE]
        raw = [alpha(proofs[k]) for k in s.NAMES]
        closed = [alpha(proofs[k]) for k in s.EXPANDED]
        bridge = alpha(proofs[s.EQUIV])
        rhs = _definitions(self.new['terms']['DEFINITION'][:115],self.new['constants'])
        def check(a=raw,b=closed,e=bridge,d=rhs):
            m.induction(s,a,b,e,surface,self.new['constants'],d)
        check()
        phantom = m.parameters(raw[0])[0]
        body = m._alpha(m.formula(s,phantom,('var','?712'),expand=False)[0])
        with self.assertRaisesRegex(ValueError,'unreflected type'):
            check(b=None,e=None,d={**rhs,s.HEAD:body})
        with self.assertRaisesRegex(ValueError,'universally quantified equivalence'):
            check(b=None,e=None)
        for group in [raw,closed,surface]:
            for i,v in enumerate(group):
                group[i] = group[(i+1)%len(group)]
                with self.subTest(i=i),self.assertRaises(ValueError):
                    check()
                group[i] = v
        typo = previous.previous.math.rename(bridge,{'?0':'?101'})
        with self.assertRaises(ValueError):
            check(e=typo)
        with self.assertRaises(ValueError):
            check(d={**rhs,s.HEAD:bridge})
        with self.assertRaises(ValueError):
            check(d={**rhs,s.HEAD:closed[0]})

    def test_primitives(self):
        proofs = {k:self.audit['auxiliary_witnesses'][k] for k in s.witnesses(self.diag)}
        heads = [e['head'] for e in self.diag['expected_exact_declaration_bindings']]
        surface = {entry['name']:_term(entry['actual']['hex'],self.new['types'],self.new['constants'],0)['alpha']
                   for entry in self.audit['exports'] if entry['name'] in s.SURFACE}
        def check(state):
            return m.registrations(previous,s,self.nested,self.old,state,self.diag,proofs,heads,surface)
        self.assertEqual(check(self.new)[0]['new_constants'],121)
        for field in ('type_rows','constant_rows'):
            rows = self.new[field]
            with self.assertRaises(ValueError):
                check({**self.new,field:[rows[1],rows[0],*rows[2:]]})
        for field in ('AXIOM','REWRITE','DEFINITION'):
            terms = self.new['terms']
            with self.assertRaises(ValueError):
                check(dict(self.new,terms={**terms,field:[*terms[field],{}]}))
        defs = self.new['terms']['DEFINITION']
        for i,row in enumerate(defs[:115]):
            tree = row['alpha']
            if tree[1][2][1] in heads:
                continue
            bad = [*defs[:i],dict(row,alpha=(*tree[:2],tree[1][2])),*defs[i+1:]]
            with self.subTest(i=i),self.assertRaises(ValueError):
                check(dict(self.new,terms=dict(self.new['terms'],DEFINITION=bad)))

    def test_packet(self):
        def accept(trace):
            return r.observer_rows(iter('\t'.join(row) for row in trace),
                                   [tuple(row[3:]) for row in trace[:3]],self.prior,self.units)
        self.assertEqual(list(accept(self.trace)),self.output)
        target = next(i for i,row in enumerate(self.trace)
                      if row[:4] == ['HABS_ROW',s.PUBLICATION,'2',s.PACKET.encode().hex()])
        for index in (target,target-1,target+1):
            with self.assertRaises(ValueError):
                accept(self.trace[:index]+self.trace[index+1:])
        broken = deepcopy(self.trace)
        broken[target][-1] = broken[target-1][-1]
        with self.assertRaises(ValueError):
            accept(broken)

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
                                                RESULT1392='c'*64,REV1392='d'*64))
            old = {}
            driver.previous.controls(old)
            arith = p.ARITH_BASE.lower()+'.ml'
            old[str(r.CLOUD/arith)] = old[str(prior/arith)] = p.BASE_ARITH_PIN
            old[str(p.ARITHMETIC)] = old[str(prior/p.ARITHMETIC.name)] = p.ARITH_PIN
            rows = p.d.archive()
            old[str(prior/(r.previous.s.ARITH.lower()+'.ml'))] = r.previous.s.ARITH_PIN
            for i,pin in {**p.STAGED,**r.previous.s.STAGED}.items():
                row = rows[i-1]
                path = p.d.catalog.base.local(row['host_source'])
                old[str(path)] = row['host_source_sha256']
                old[str(prior/path.name)] = pin
            old[str(prior/self.decoder.ext.BOOT)] = 'previous bootstrap'
            old[str(prior/'knot-plan.json')] = 'previous plan'
            loaded = ['Sample_'+str(i) for i in range(1428)]+s.PREVIOUS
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
                with patch.dict(old),self.subTest(missing=path),self.assertRaisesRegex(ValueError,'byte control'):
                    old.pop(str(path))
                    inventory()
                with patch.dict(old,{str(path):'0'*64}),self.subTest(path=path),self.assertRaisesRegex(ValueError,'byte control'):
                    inventory()
            bound = {}
            driver.selection(self.prior,bound)
            self.assertTrue(bound.items() <= expected.items())
            for i,u in enumerate(loaded):
                for ext in ('.cmi','.cmo'):
                    name = u.lower()+ext
                    self.assertEqual(expected[str(build/name)],name)
                    self.assertEqual(str(prior/name) in expected,i>=1398)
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
            common = dict(first=1393,last=1404,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**common,commands=7,sources=12,registered_units=1872,exports=99,
                           declarations=82,new_types=self.types,new_constants=121,new_definitions=115,
                           type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA[True],renamings=len(self.audit['renamings']),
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
        self.assertEqual(set(driver.PROTOCOL),set((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_','COMMITTED_')))
        def events(lines):
            return r.protocol(BytesIO(('\n'.join(lines)+'\n').encode()))
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN',
                  *['\t'.join([k,previous.s.TERMINAL,*fields]) for k,_,*fields in self.trace[:4]],
                  'CLOUD_STAGE2_STATE_END\tBYTES\t3\t3247\t34\t96\t3433']
        rows = ['\t'.join(row) for row in self.trace]
        stream = events([*before,'COMMITTED_BEGIN',*rows])
        state,names = r.boundary(events(before),stream)
        self.assertEqual(state,[before[-1]])
        def check(stream):
            return r.observer_rows(stream,names,self.prior,self.units)
        self.assertEqual(list(check(stream)),self.output)
        for bad in (before[:-1],before+['trailing'],before+['COMMITTED_BEGIN'],before+['BYTES_REGISTER'],
                    before+['CLOUD_STAGE2_STATE_END\tDECODER\t0'],['Exception: failed']+before):
            with self.subTest(last=bad[-1]),self.assertRaises(ValueError):
                altered = events(bad+['COMMITTED_BEGIN',*rows])
                r.boundary(events(before),altered)
                check(altered)
        for tag in ('COMMITTED_LOADING','COMMITTED_REGISTER','HABS_END','COMMITTED_UNITS','COMMITTED_END','COMMITTED_COMPLETE'):
            idx = next(i for i,r0 in enumerate(self.trace) if r0[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                check(iter(rows[:idx]+rows[idx+1:]))
        with self.assertRaises(ValueError):
            check(iter(rows[:2]+[rows[2]+'00']+rows[3:]))

    def test_control_pins(self):
        monitor,pin,_,_ = r.checker_pins()
        self.assertEqual(pin,p.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'REV1392',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins()
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'reviewer'):
            r.prior_checker()

    def test_summary_and_lineage(self):
        with ExitStack() as stack:
            for pair,last in (((self.decoder,driver.previous.previous.previous.previous.previous),715),
                              ((r.history,driver.previous.previous.previous.previous),1001),
                              ((previous.previous.previous,driver.previous.previous.previous),1128),
                              ((previous.previous,driver.previous.previous),1350),
                              ((previous,driver.previous),1363),((r,driver),1392)):
                for module in pair:
                    stack.enter_context(patch.multiple(module,**{'RESULT'+str(last):'a'*64,'REV'+str(last):'b'*64}))
            stack.enter_context(patch.multiple(driver.previous.previous.previous.previous.previous.base,
                                               RESULT715='a'*64,REV715='b'*64))
            keys,args = r.lineage(self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1392))
            self.assertEqual(len(keys),23)
        summary = dict(first=1393,last=1404,sources=12,commands=7,registered_units=1872,
                    exports=99,declarations=82,new_types=self.types,new_constants=121,new_definitions=115,
                    type_witnesses=6,audit_reproduced=True,plan_sha256=s.PLAN_SHA[True],renamings=len(self.audit['renamings']),
                    result_sha256='a'*64,audit_sha256='b'*64,runtime_log_sha256='c'*64,
                    full_port_complete=False,proof_acceptance=False,**keys,**driver.summary())
        r.check_summary(summary,keys)
        for k,v in [('new_types',{}),('type_witnesses',0),('inductive_relations',[]),
                    ('relation_witnesses',11),('statements_changed',False),('source_changes',3),
                    ('diagnostic_normalization',False),('registered_body_sha256','f'*64),
                    ('generated_bindings',3),('renamed_quotations',1),('changed_modules',[]),('tactic_changes',[]),
                    ('registered_units',1810),('deferred_orders',[603]),('new_definitions',187),
                    ('new_constants',192),('first',1363),('extra',1),('knot1392_review_sha256','1'*64)]:
            with self.subTest(key=k),self.assertRaises(ValueError):
                r.check_summary({**summary,k:v},keys)


if __name__ == '__main__':
    unittest.main()
