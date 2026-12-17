"""Synthetic, offline tests only. No replay, commands or actual proof credit."""
from contextlib import chdir, ExitStack
from io import BytesIO
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r
p = r.p
with chdir(r.CLOUD.parents[1]):
    import hol_knot_joined as driver
    from test_hol_knot_scan_retry import templates as short_jobs
    from test_hol_joined_fixture import complete
from hol_stage2_inductives import _eq, _fun, _hoist, _type
from hol_stage2_linux_audit_v1 import _alpha, BOOL


def templates():
    jobs = short_jobs()
    jobs[-2]['seconds'],jobs[-1]['seconds'] = 30,3600
    return jobs[:1]*109+jobs[1:]


def extra_predicate(*states):
    n = _type('num')
    stack = _type('list',n)
    target = _type('list',_type('option',n))
    ty = _fun(n,_fun(n,stack),target,stack,target,BOOL)
    for state in states:
        state['constants']['source_hRun'] = ty
        state['constant_rows'].append(('source_hRun',ty))
        state['terms']['DEFINITION'].append(dict(free_variables=0,alpha=_alpha(
            _eq(ty,('c','source_hRun',ty),_hoist()[0]))))


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decoder = r.history.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.monitor,cls.pins,cls.terms,cls.nested = r.checker_pins()
        cls.prior = r.preview_prefix()
        cls.plan,cls.files,cls.runs,cls.block,cls.stats = r.recipe(cls.prior,cls.terms)
        cls.units = [u for units,_ in cls.runs for u in units]
        cls.fixtures = complete()
        states = [cls.fixtures[0][0]]+[item[1] for item in cls.fixtures]
        if 'source_hRun' not in states[0]['constants']:
            extra_predicate(*states)
        reports = [stage.audit_records(*fixture) for stage,fixture in zip(driver.SEGMENTS,cls.fixtures,strict=True)]
        cls.audit = json.loads(p.encoded(dict(segments=reports,proof_acceptance=False,full_port_complete=False)))
        cls.types = {k:v for row in reports for k,v in row['registrations']['new_types'].items()}
        cls.renames = [len(row['renamings']) for row in reports]

    def test_sources(self):
        preview = r.fixture()
        self.assertIs(preview.pop('component_replay_accepted'),False)
        self.assertEqual(preview,driver.static_preview())
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual((self.plan,self.files,self.units,self.block),
                         (plan,dict(files,**{'knot-plan.json':p.encoded(plan)}),units,
                          driver.continuation(plan,units)))
        jobs = driver.schedule(r.BUILD,templates(),units,opens)
        self.assertEqual([j['seconds'] for j in jobs],[90]*22+[30,3600])
        self.assertEqual([(j['label'],j['command'],set(j['outputs'])) for j in jobs],
                         r.schedule(dict(commands=templates()),self.runs))
        with self.assertRaisesRegex(ValueError,'different joined driver pins'):
            with patch.object(r,'RESULT1350','1'*64 if r.RESULT1350 != '1'*64 else '2'*64):
                r.checker_pins()
        for stage in r.STAGES:
            with patch.dict(stage.PINS,{stage.MONITOR:'0'*64}),self.assertRaises(ValueError):
                r.checker_pins()
        with patch.object(r,'RESULT1350',None),self.assertRaisesRegex(ValueError,'still unverified'):
            r.review()

    def test_summary(self):
        sample = dict(**r.coverage(self.stats),registered_units=1887,new_types=self.types,
                      new_constants=556,new_definitions=524,renamings=sum(self.renames),
                      segment_renamings=self.renames,audit_reproduced=True,
                      audit_sha256='a'*64,runtime_log_sha256='b'*64,result_sha256='c'*64)
        def check():
            r.check_summary(sample,{},self.stats,self.audit)
        check()
        for key,value in [('segment_renamings',[]),('full_port_complete',True),('new_constants',555),
                          ('component_replay_accepted',True),('commands',25),('proof_acceptance',0),
                          ('new_definitions',523),('plan_sha256','0'*64),('sources',68)]:
            with patch.dict(sample,{key:value}),self.subTest(key=key),self.assertRaises(ValueError):
                check()
        for i,row in enumerate(self.audit['segments']):
            for entry in ({'proof_acceptance':True},{'extra':True},{'witnesses':{}},{'exports':[]},
                          {'declarations':[]},{'full_port_complete':True}):
                with patch.dict(row,entry),self.subTest(stage=i,key=list(entry)),self.assertRaises(ValueError):
                    check()
            with patch.dict(row['registrations'],new_definitions=0),self.assertRaises(ValueError):
                check()
        with patch.dict(self.audit,segments=self.audit['segments'][:-1]),self.assertRaises(ValueError):
            check()
        with patch.dict(self.audit['segments'][3],inherited_body_sha256='a'*64),self.assertRaises(ValueError):
            check()

    def test_math(self):
        for i,(old,new,plan,trace,prior,units) in enumerate(self.fixtures):
            self.assertEqual(plan,self.plan['segments'][i])
            self.assertEqual(units,self.runs[i][0])
            names = [tuple(row[3:]) for row in trace[:4 if i==3 else 3]]
            def replay(data):
                rows = r.STAGES[i].observer_rows(iter('\t'.join(row) for row in data),names,prior,units)
                return r.segment_review(i,self.nested,old,new,plan,self.audit['segments'][i],rows,self.stats[i])
            facts = replay(trace)
            self.assertEqual(facts['new_constants'],r.DELTAS[i][0])
            self.assertEqual(len(facts['auxiliary_witness_sha256']),[12,6,13,2][i])
            j = next(k for k,row in enumerate(trace) if row[0] == r.PHASES[i]+'_WITNESS')
            with self.assertRaises(ValueError):
                replay(trace[:j]+trace[j+1:])
            with patch.dict(self.audit['segments'][i],renamings=[{}]),self.assertRaises(ValueError):
                replay(trace)

    def test_lineage(self):
        with ExitStack() as stack:
            right = driver
            for row,left in ((1350,r),(1128,r.previous),(1001,r.history),(715,self.decoder)):
                for module in (left,right):
                    pins = {'RESULT'+str(row):'a'*64,'REV'+str(row):'b'*64}
                    stack.enter_context(patch.multiple(module,**pins))
                if row == 715:
                    stack.enter_context(patch.multiple(right.base,**pins))
                else:
                    right = right.previous
            keys,args = r.lineage(self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1350))
            self.assertEqual(len(keys),19)
            self.assertEqual(args[-3:],['--through1350',str(driver.PRIOR),'a'*64])
            self.assertEqual(driver.PRIOR,r.previous.BUILD)
            self.assertEqual(args[::3],['--through'+str(i) for i in driver.ROWS])
            argv = [sys.executable,'-B','-u',self.monitor.DRIVER,'--build',str(r.BUILD),
                    *args,'--review-sha256',r.REV1350,'--last','1417','--execute']
            with patch.object(self.monitor,'__file__',str(r.CLOUD/'hol_joined_exit.py')):
                self.assertEqual(self.monitor._execution(argv).RESULT,{self.monitor.DRIVER:'knot-result.json'})
                with self.assertRaises(ValueError):
                    self.monitor._execution(argv[:-2]+['1404','--execute'])

    def test_transitions(self):
        """Splice real observer formats for all 76 units. Substitute only synthetic state decoding."""
        trace = self.fixtures[0][3]
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN','SPLIT_BEGIN',
                  *['\t'.join([k,p.TERMINAL,*fields]) for k,_,*fields in trace[:4]],
                  'CLOUD_STAGE2_STATE_END\tSPLIT\t3\t2907\t34\t84\t3069']
        lines = before.copy()
        states = {'SPLIT':self.fixtures[0][0]}
        for phase,stage,(_,new,_,rows,_,_) in zip(r.PHASES,r.STAGES,self.fixtures,strict=True):
            states[phase] = new
            lines.append(phase+'_BEGIN')
            lines.extend('\t'.join(row) for row in rows)
            lines.append('\t'.join(['CLOUD_STAGE2_STATE_END',phase,*map(str,stage.s.AFTER)]))
        def decode(data,phase,shape):
            self.assertEqual(data,['\t'.join(['CLOUD_STAGE2_STATE_END',phase,*map(str,shape)])])
            return states[phase]
        def stream(data):
            return ((row+'\n').encode() for row in data)
        def check(data):
            with patch.object(r.history,'read_state',side_effect=decode):
                return r.transitions(stream(before),stream(data),self.fixtures[0][4],self.runs,
                                     self.plan,self.audit,self.stats,self.nested)
        facts,hashes = check(lines)
        self.assertEqual(list(hashes),['SPLIT',*r.PHASES])
        self.assertEqual([f['registered_units_after'] for f in facts],[1826,1858,1872,1887])
        self.assertTrue(all('component_replay_accepted' not in f for f in facts))
        # Isolate framing tests from expensive term reconstruction already checked above.
        with patch.object(r,'segment_review',side_effect=lambda *a:{}):
            for phase in r.PHASES:
                for suffix in ('BEGIN','UNITS','COMPLETE','END'):
                    i = next(i for i,row in enumerate(lines) if row.split('\t',1)[0] == phase+'_'+suffix)
                    with self.subTest(phase=phase,suffix=suffix),self.assertRaises(ValueError):
                        check(lines[:i]+lines[i+1:])
            for bad in (lines+['trailing'],lines+['SCAN_BEGIN'],lines+['Fatal error: fixture'],
                        lines[:5]+[lines[5]+'00']+lines[6:],lines[:lines.index('FINAL_BEGIN')]):
                with self.assertRaises(ValueError):
                    check(bad)
        with self.assertRaises(ValueError):
            r.history.read_state([before[-1]],'SPLIT',r.scan.s.BASE)
        with self.assertRaises(ValueError):
            list(r.final.protocol(BytesIO(b'FINAL_END')))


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
            pins = self.pins
            stack.enter_context(patch.multiple(r,PRIOR=prior,BUILD=build,FOLDER=folder,HERE=here,
                                                OLD=folder/'component-review.json',
                                                RESULT1350='c'*64,REV1350='d'*64))
            old = {}
            driver.previous.controls(old)
            arith = p.ARITH_BASE.lower()+'.ml'
            old[str(r.CLOUD/arith)] = old[str(prior/arith)] = p.BASE_ARITH_PIN
            old[str(p.ARITHMETIC)] = old[str(prior/p.ARITHMETIC.name)] = p.ARITH_PIN
            rows = p.d.archive()
            old[str(r.CLOUD/'hol_parallel_hashes.py')] = self.lfp.DRIVERS['hol_parallel_hashes.py']
            for i,pin in p.STAGED.items():
                row = rows[i-1]
                path = p.d.catalog.base.local(row['host_source'])
                old[str(path)] = row['host_source_sha256']
                old[str(prior/path.name)] = pin
            old[str(prior/self.decoder.ext.BOOT)] = 'previous bootstrap'
            old[str(prior/'knot-plan.json')] = 'previous plan'
            loaded = ['Sample_'+str(i) for i in range(1381)]+r.scan.s.PREVIOUS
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
                                   saved,self.plan,files,pins)
            expected = inventory()
            for path in r.previous.PINS:
                with patch.dict(old),self.subTest(missing=path),self.assertRaisesRegex(ValueError,'split control'):
                    old.pop(str(path))
                    inventory()
                with patch.dict(old,{str(path):'0'*64}),self.subTest(path=path),self.assertRaisesRegex(ValueError,'split control'):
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
            with patch.dict(old,{str(r.CLOUD/'hol_parallel_hashes.py'):'0'*64}),self.assertRaisesRegex(ValueError,'runtime policy'):
                inventory()
            jobs = r.schedule(previous,self.runs)
            commands,inputs = [],expected.copy()
            for label,args,outs in jobs:
                outputs = {k:'3'*64 for k in outs}
                commands.append(dict(label=label,command=args,outputs=outputs,runner_sha256=self.decoder.PARALLEL_SHA))
                inputs.update(outputs)
            def save(path,data):
                path.write_bytes(p.encoded(data))
                return p.digest(path.read_bytes())
            origins,args = r.lineage(self.decoder,self.irun,self.lfp)
            common = dict(first=1351,last=1417,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**r.coverage(self.stats),**origins,audit_sha256=common['audit_sha256'],
                           registered_units=1887,new_types=self.types,new_constants=556,new_definitions=524,
                           audit_reproduced=True,renamings=sum(self.renames),segment_renamings=self.renames,
                           runtime_log_sha256='1'*64)
            monitor = Mock(DRIVER='verification/cloud/'+r.DRIVER.name)
            monitor.verify.side_effect = lambda argv:dict(wait_status=0,exit_code=0,signal=None,
                                                          result_sha256=summary['result_sha256'])
            stack.enter_context(patch.object(r.previous,'receipts',return_value=build/'synthetic.log'))
            def verify():
                summary['result_sha256'] = save(build/'knot-result.json',result)
                save(here/'checked-replay.json',summary)
                return r.verify_evidence(self.decoder,self.lfp,monitor,previous,files,self.runs,jobs,
                                         expected,self.stats,origins,args)
            self.assertEqual(verify()[:3],(summary,result,self.audit))
            self.assertEqual(monitor.verify.call_args.args[0],[sys.executable,'-B','-u',monitor.DRIVER,
                    '--build',str(build),*args,'--review-sha256','d'*64,'--last','1417','--execute'])
            for command in commands:
                with patch.dict(command,command=command['command']+['-wrong']),self.assertRaisesRegex(ValueError,'wrong command'):
                    verify()
            with patch.dict(commands[1],runner_sha256='2'*64),self.assertRaisesRegex(ValueError,'wrong command'):
                verify()
            with patch.dict(inputs,extra='6'*64),self.assertRaisesRegex(ValueError,'input/output'):
                verify()
            (build/'extra.cmi').write_bytes(b'unknown')
            with self.assertRaisesRegex(ValueError,'unlisted staged'):
                verify()



if __name__ == "__main__":
    unittest.main()
