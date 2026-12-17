"""Independent offline checks, using a synthetic protocol fixture with placeholder theorem terms."""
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
    import hol_knot_final_schedule as driver
    from test_hol_knot_final_schedule import templates
    from test_hol_final_fixture import complete
from hol_stage2_inductives import _eq, _fun, _hoist, _type
from hol_stage2_linux_audit_v1 import _alpha, BOOL
from hol_stage2_linux_audit_v1 import _term


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decoder = r.history.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.monitor,cls.driver_pin,cls.terms,cls.nested = r.checker_pins()
        cls.old,cls.new,cls.expected,cls.trace,cls.prior,cls.units = complete()
        cls.plan,cls.files,units,cls.opens,cls.block = s.recipe(previous,cls.prior,cls.terms)
        if cls.plan != cls.expected or units != cls.units:
            raise ValueError('source discrepancy')
        # Extend just the fixture state with the original row 18 least predicate.
        n = _type('num')
        stack = _type('list',n)
        target = _type('list',_type('option',n))
        ty = _fun(n,_fun(n,stack),target,stack,target,BOOL)
        for state in (cls.old,cls.new):
            state['constants']['source_hRun'] = ty
            state['constant_rows'].append(('source_hRun',ty))
            state['terms']['DEFINITION'].append(dict(free_variables=0,alpha=_alpha(
                _eq(ty,('c','source_hRun',ty),_hoist()[0]))))
        cls.original = {n.lower()+'.ml':cls.files[n.lower()+'.ml'] for n in cls.units[:-2]}
        cls.audit = json.loads(p.encoded(driver.segment.audit_records(cls.old,cls.new,cls.plan,cls.trace,cls.prior,units)))
        cls.types = cls.audit['registrations']['new_types']
        cls.output = list(r.observer_rows(iter('\t'.join(row) for row in cls.trace),
                          [tuple(row[3:]) for row in cls.trace[:4]],cls.prior,units))

    def test_static(self):
        actual = s.fixture(previous,self.terms)
        preview = driver.static_preview()
        self.assertEqual({k:actual[k] for k in preview},preview)
        self.assertEqual(actual['source_changes'],0)
        self.assertFalse(actual['proof_acceptance'] or actual['full_port_complete'] or actual['component_replay_accepted'])
        self.assertEqual(actual['expected_commands'],7)
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual((plan,units,opens),(self.plan,self.units,self.opens))
        self.assertEqual({k:self.files[k] for k in files},files)
        self.assertEqual(driver.segment.continuation(plan,units),self.block)
        jobs = driver.common.schedule(r.BUILD,templates(),units,opens,driver.committed,driver.segment)
        self.assertEqual([(j['label'],j['command'],set(j['outputs'])) for j in jobs],
                         r.schedule(dict(commands=templates()),units,opens))

    def test_source(self):
        for prior in (self.prior[::-1],self.prior[1:],self.prior+self.units[:1]):
            with self.assertRaises(ValueError):
                s.prerequisites(previous,prior,s.archive(previous))
        for name in self.original:
            with self.subTest(name=name),self.assertRaises(ValueError):
                s.source_review(previous,self.plan,{**self.original,name:self.original[name]+b' '})
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_witnesses','ordered_sources'):
            plan = dict(self.plan,**{key:self.plan[key][::-1]})
            with self.assertRaises(ValueError):
                s.source_review(previous,plan,self.original)
        with self.assertRaises(ValueError):
            s.observer(previous,self.plan,dict(self.terms,**{
                'hol_knot_scan_terms.py':self.terms['hol_knot_scan_terms.py'].replace(b'type_match',b'bad')}))
        with self.assertRaises(ValueError):
            s.continuation(previous,self.units[::-1])

    def check_trace(self,events,audit=None):
        checked = dict(exports=77,declarations=67,new_types=self.types,renamings=len(self.audit['renamings']))
        return m.mathematical_review(previous,s,self.nested,self.old,self.new,self.plan,
                                     self.audit if audit is None else audit,checked,deque(events))

    def test_closure(self):
        original = s.archive(previous)
        rows = original['ordered_units']
        external = {u for row in rows for u in row['dependency_units']}-{r['unit'] for r in rows}
        actual = sorted(external-set(self.prior))+self.prior
        s.prerequisites(previous,actual,original,live=True)
        with self.assertRaisesRegex(ValueError,'baseline'):
            s.prerequisites(previous,self.prior,original,live=True)
        broken = deepcopy(original)
        late = broken['ordered_units'][602]
        late['dependencies']['required_initializers'].append(rows[-1]['unit'])
        late['dependency_units'].append(rows[-1]['unit'])
        with self.assertRaisesRegex(ValueError,'unready'):
            s.prerequisites(previous,actual,broken,live=True)
        shifted = actual.copy()
        shifted.remove(rows[602]['unit'])
        shifted.insert(shifted.index(rows[601]['unit'])+1,rows[602]['unit'])
        with self.assertRaisesRegex(ValueError,'registry'):
            s.prerequisites(previous,shifted,original)
        with self.assertRaisesRegex(ValueError,'closure'):
            s.prerequisites(previous,actual,dict(original,ordered_units=rows[:-1]))

    def test_claims(self):
        for key,value in (('expected_free_variables',['x']),('expected_hypotheses',['T']),
                          ('name','different'),('quotation_sha256','f'*64),('original_quotation','T')):
            changed = s.archive(previous)
            changed['ordered_units'][-1]['intended_exports'][-1][key] = value
            with patch.object(s,'archive',return_value=changed),self.subTest(key=key),self.assertRaises(ValueError):
                s.source_review(previous,self.plan,self.original)
        for key in ('definition_invocations','datatype_invocations'):
            changed = s.archive(previous)
            changed['ordered_units'][1414][key] = []
            with patch.object(s,'archive',return_value=changed),self.subTest(key=key),self.assertRaises(ValueError):
                s.source_review(previous,self.plan,self.original)

    def test_typed_trace(self):
        result = self.check_trace(self.output)
        self.assertEqual(result['bodies'],dict(new_definition=48,new_recursive_definition=19))
        self.assertEqual(len(result['constructor_links']),1)
        self.assertEqual(len(result['auxiliary_witness_sha256']),2)
        self.assertEqual(len(result['checked_inherited_predicates']),6)
        self.assertEqual(list(result['callback_equation_sha256']),s.PROJECTIONS)
        for tag in ('FINAL_EXPORT','FINAL_DECLARATION','FINAL_HEAD','FINAL_WITNESS'):
            bad = deepcopy(self.output)
            event = next(x for x in bad if x[0] == tag)
            event[-1] = '00'
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                self.check_trace(bad)
        for key in ('exports','declarations','witnesses','registrations','renamings','datatype_constants',
                    'callback_projections','abbreviations','inherited_body_sha256'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.check_trace(self.output,{**self.audit,key:{}})
        with self.assertRaises(ValueError):
            self.check_trace(self.output+[self.output[-1]])

    def test_closed_terms(self):
        for tag in ('FINAL_EXPORT','FINAL_DECLARATION','FINAL_WITNESS'):
            for index in (2,3):
                broken = deepcopy(self.output)
                next(row for row in broken if row[0] == tag)[index] = '1'
                with self.subTest(tag=tag,index=index),self.assertRaises(ValueError):
                    self.check_trace(broken)
        with self.assertRaises(ValueError):
            self.check_trace([*self.output[:-2],*self.output[-2:][::-1]])
        with self.assertRaises(ValueError):
            self.check_trace([['FINAL_REPARSE',self.output[0][1],self.output[0][-1]],*self.output])

    def test_position_sensitive_projections(self):
        equations = {entry['head']:_term(row['actual']['hex'],self.new['types'],self.new['constants'],0)
                     for entry,row in zip(self.plan['expected_exact_declaration_bindings'],self.audit['declarations'],strict=True)}
        m.projections(s,equations,self.new['constants'])
        # Substitute a different bound field with the same type, leaving the
        # applied selector, all constructor arguments and quantifiers intact.
        def swap(tree,index,wanted):
            if tree[1][0:2] == ('c','!'):
                return ('a',tree[1],('l',tree[2][1],swap(tree[2][2],index,wanted)))
            self.assertEqual(tree[2][:2],('bound',5-index))
            return ('a',tree[1],('bound',5-wanted,tree[2][2]))
        for i,t in enumerate(m.fields()):
            for j,u in enumerate(m.fields()):
                if i == j or t != u:
                    continue
                key = s.PROJECTIONS[i]
                corrupt = {key:dict(alpha=swap(equations[key]['alpha'],i,j))}
                with self.subTest(i=i,j=j),self.assertRaisesRegex(ValueError,'selector'):
                    m.projections(s,{**equations,**corrupt},self.new['constants'])

    def test_primitives(self):
        proofs = {k:self.audit['witnesses'][k] for k in s.NAMES}
        heads = {e['head']:e['kind'] for e in self.plan['expected_exact_declaration_bindings']}
        def check(state):
            return m.registrations(previous,s,self.nested,self.old,state,self.plan,proofs,heads)
        self.assertEqual(check(self.new)[0]['new_constants'],71)
        for field in ('type_rows','constant_rows'):
            rows = self.new[field]
            with self.assertRaises(ValueError):
                check({**self.new,field:[rows[1],rows[0],*rows[2:]]})
        for field in ('AXIOM','REWRITE','DEFINITION'):
            terms = self.new['terms']
            with self.assertRaises(ValueError):
                check(dict(self.new,terms={**terms,field:[*terms[field],{}]}))
        defs = self.new['terms']['DEFINITION']
        for i,row in enumerate(defs[:69]):
            tree = row['alpha']
            if tree[1][2][1] in heads:
                continue
            bad = [*defs[:i],dict(row,alpha=(*tree[:2],tree[1][2])),*defs[i+1:]]
            with self.subTest(i=i),self.assertRaises(ValueError):
                check(dict(self.new,terms=dict(self.new['terms'],DEFINITION=bad)))

    def test_inherited(self):
        for index in range(6):
            rows = self.old['terms']['DEFINITION']
            with patch.dict(self.old['terms'],DEFINITION=rows[:index]+rows[index+1:]),self.assertRaises(ValueError):
                m.inherited(previous,self.old)
        for key in [*previous.math.OPS,previous.math.GOOD]:
            with patch.dict(self.old['constants'],{key:BOOL}),self.assertRaises(ValueError):
                m.inherited(previous,self.old)

        with patch.dict(self.old['types'],scan_step=1),self.assertRaises(ValueError):
            m.inherited(previous,self.old)

    def test_parser_table(self):
        def accept(trace):
            return r.observer_rows(iter('\t'.join(row) for row in trace),
                                   [tuple(row[3:]) for row in trace[:4]],self.prior,self.units)
        self.assertEqual(list(accept(self.trace)),self.output)
        target = next(i for i,row in enumerate(self.trace) if row[:3] == ['HABS_ROW',s.UNIT,'2'])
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
                                                RESULT1404='c'*64,REV1404='d'*64))
            old = {}
            driver.previous.controls(old)
            arith = p.ARITH_BASE.lower()+'.ml'
            old[str(r.CLOUD/arith)] = old[str(prior/arith)] = p.BASE_ARITH_PIN
            old[str(p.ARITHMETIC)] = old[str(prior/p.ARITHMETIC.name)] = p.ARITH_PIN
            rows = p.d.archive()
            old[str(prior/(r.previous.previous.s.ARITH.lower()+'.ml'))] = r.previous.previous.s.ARITH_PIN
            for i,pin in {**p.STAGED,**r.previous.previous.s.STAGED,1393:r.previous.s.STAGED[True],1394:r.previous.s.PUBLIC_STAGED}.items():
                row = rows[i-1]
                path = p.d.catalog.base.local(row['host_source'])
                old[str(path)] = row['host_source_sha256']
                old[str(prior/path.name)] = pin
            old[str(prior/self.decoder.ext.BOOT)] = 'previous bootstrap'
            old[str(prior/'knot-plan.json')] = 'previous plan'
            loaded = ['Sample_'+str(i) for i in range(1442)]+s.PREVIOUS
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
                with patch.dict(old),self.subTest(missing=path),self.assertRaisesRegex(ValueError,'commitment control'):
                    old.pop(str(path))
                    inventory()
                with patch.dict(old,{str(path):'0'*64}),self.subTest(path=path),self.assertRaisesRegex(ValueError,'commitment control'):
                    inventory()
            bound = {}
            driver.selection(self.prior,bound)
            self.assertTrue(bound.items() <= expected.items())
            for i,u in enumerate(loaded):
                for ext in ('.cmi','.cmo'):
                    name = u.lower()+ext
                    self.assertEqual(expected[str(build/name)],name)
                    self.assertEqual(str(prior/name) in expected,i>=1430)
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
            common = dict(first=1405,last=1417,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**common,commands=7,sources=13,registered_units=1887,exports=77,
                           declarations=67,new_types=self.types,new_constants=71,new_definitions=69,
                           type_witnesses=2,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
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
        self.assertEqual(set(driver.PROTOCOL),set((*p.d.PREFIXES,'HISTORY_','SPLIT_','SCAN_','BYTES_','HBYTES_','COMMITTED_','FINAL_')))
        def events(lines):
            return r.protocol(BytesIO(('\n'.join(lines)+'\n').encode()))
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN','SCAN_BEGIN','BYTES_BEGIN','COMMITTED_BEGIN',
                  *['\t'.join([k,previous.s.TERMINAL,*fields]) for k,_,*fields in self.trace[:5]],
                  'CLOUD_STAGE2_STATE_END\tCOMMITTED\t3\t3362\t34\t99\t3554']
        rows = ['\t'.join(row) for row in self.trace]
        stream = events([*before,'FINAL_BEGIN',*rows])
        state,names = r.boundary(events(before),stream)
        self.assertEqual(state,[before[-1]])
        def check(stream):
            return r.observer_rows(stream,names,self.prior,self.units)
        self.assertEqual(list(check(stream)),self.output)
        for bad in (before[:-1],before+['trailing'],before+['FINAL_BEGIN'],before+['BYTES_REGISTER'],
                    before+['CLOUD_STAGE2_STATE_END\tDECODER\t0'],['Exception: failed']+before):
            with self.subTest(last=bad[-1]),self.assertRaises(ValueError):
                altered = events(bad+['FINAL_BEGIN',*rows])
                r.boundary(events(before),altered)
                check(altered)
        for tag in ('FINAL_LOADING','HABS_END','FINAL_UNITS','FINAL_END','FINAL_COMPLETE'):
            idx = next(i for i,r0 in enumerate(self.trace) if r0[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                check(iter(rows[:idx]+rows[idx+1:]))
        with self.assertRaises(ValueError):
            check(iter(rows[:2]+[rows[2]+'00']+rows[3:]))

    def test_control_pins(self):
        monitor,pin,_,_ = r.checker_pins()
        self.assertEqual(pin,p.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'REV1404',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins()
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'reviewer'):
            r.prior_checker()

    def test_summary_and_lineage(self):
        with ExitStack() as stack:
            left,right = r,driver
            for last in (1404,1392,1363,1350,1128,1001,715):
                if last == 1001:
                    left = r.history
                if last == 715:
                    left = self.decoder
                for module in (left,right):
                    stack.enter_context(patch.multiple(module,**{'RESULT'+str(last):'a'*64,'REV'+str(last):'b'*64}))
                if last == 715:
                    stack.enter_context(patch.multiple(right.base,RESULT715='a'*64,REV715='b'*64))
                else:
                    if last > 1128:
                        left = left.previous
                    right = right.previous
            keys,args = r.lineage(self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1404))
            self.assertEqual(len(keys),25)
        summary = dict(first=1405,last=1417,sources=13,commands=7,registered_units=1887,
                    exports=77,declarations=67,new_types=self.types,new_constants=71,new_definitions=69,
                    type_witnesses=2,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=len(self.audit['renamings']),
                    result_sha256='a'*64,audit_sha256='b'*64,runtime_log_sha256='c'*64,
                    full_port_complete=False,proof_acceptance=False,**keys,**driver.summary())
        r.check_summary(summary,keys)
        for k,v in [('new_types',{}),('type_witnesses',0),('inductive_relations',['wrong']),
                    ('relation_witnesses',11),('statements_changed',False),('source_changes',3),
                    ('proof_acceptance',True),('full_port_complete',True),
                    ('generated_bindings',3),('renamed_quotations',1),('callback_projections',s.PROJECTIONS[::-1]),
                    ('registered_units',1810),('deferred_orders',[603]),('new_definitions',187),
                    ('new_constants',192),('first',1363),('extra',1),('knot1392_review_sha256','1'*64)]:
            with self.subTest(key=k),self.assertRaises(ValueError):
                r.check_summary({**summary,k:v},keys)


if __name__ == '__main__':
    unittest.main()
