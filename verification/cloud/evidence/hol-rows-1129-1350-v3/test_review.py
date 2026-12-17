"""Offline typed fixtures, adverse records and schedule checks. No proof execution."""
from collections import deque
from contextlib import chdir, ExitStack
from copy import deepcopy
from io import BytesIO
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r
s = r.s
with chdir(r.CLOUD.parents[1]):
    import hol_knot_split_long as driver
    from test_hol_knot_split_long import templates
from test_hol_knot_inductive import fixture, raw
from test_hol_knot_abbrevs import records
from test_hol_knot_lfp_segment import letter_codes
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun
from hol_stage2_linux_audit_v1 import BOOL, _alpha


def sample(plan,units,prior):
    """Typed synthetic trace using the actual auxiliary theorem encodings and IDs.

    Simple test equations stand in for ordinary source declarations. These
    records exist in memory only and are never used to certify a replay.
    """
    old,new,proofs,_ = fixture(plan)
    old_heads = set(s.d.PENDING_HEADS)|set(s.h.history.OWNERS)
    steps = {'source_splitInstallDecl','source_actualCachedInstallDecl'}
    ty,body,_ = driver.irun.audit.relation(568)
    run = 'source_fueledRun'
    eq = _alpha(_eq(ty,('c',run,ty),body))
    def projection(a,b):
        return r.math.projection(('var',a),('var',b))
    def schemes(t):
        if t[0] == 'c' and t[1].startswith('source_indexed'):
            yield t[1],t[2]
        elif t[0] in ('a','l'):
            yield from schemes(t[1])
            yield from schemes(t[2])
    for state in old,new:
        state['types'].update(constant_val=0,option=1,reducibility_hint=0,rec_rule=0)
        state['constants'].update(schemes(projection('?465167','?465200')))
    old['type_rows'] = list(old['types'].items())
    new['type_rows'] = [(s.TYPE,0),*old['type_rows']]
    for state in old,new:
        state['constants'].update({k:BOOL for k in old_heads})
        state['constants'].update({run:ty,'test_value':('var','T')})
        state['terms']['DEFINITION'].append(dict(alpha=eq,free_variables=0))
    for key in steps:
        del old['constants'][key]
    old['constant_rows'] = list(old['constants'].items())
    new['constant_rows'] = new['constant_rows'][:194]+old['constant_rows']
    val = raw(('c','T',BOOL))
    output = [['SPLIT_EXPORT',e['name'],'0','0',val,val] for e in plan['expected_exact_exports']]
    index, = [i for i,row in enumerate(output) if row[1] == r.math.PROJECTION]
    output[index][4:] = [raw(projection('?44','?43'))]*2
    output.insert(index,['SPLIT_RENAME',r.math.PROJECTION,'?41,?42','?44,?43',raw(projection('?41','?42'))])
    by_head = {x['alpha'][1][2][1]:x for x in new['terms']['DEFINITION']}
    for row in plan['expected_exact_declaration_bindings']:
        label,head = row['name'],row['head']
        ty = new['constants'][head]
        const,value = ('c',head,ty),('c','test_value',ty)
        theorem = raw(_eq(ty,const,value))
        body = value
        if row['kind'] == 'new_recursive_definition':
            code,code_ty = letter_codes(head)
            f,n = ('v','f',_fun(code_ty,ty)),('v','n',code_ty)
            predicate = _bind(None,[f],_all([n],_eq(ty,_app(f,n),value)))
            body = _app(('c','@',_fun(_fun(f[2],BOOL),f[2])),predicate,code)
            output.append(['SPLIT_HEAD',label,head,raw(_eq(ty,('v',head,ty),value))])
        by_head[head]['alpha'] = _alpha(_eq(ty,const,body))
        output.append(['SPLIT_DECLARATION',label,'0','0',theorem,theorem])
    auxiliary = []
    rule_heads = {row['witnesses'][0]:row['head'] for row in plan['expected_inductive_bindings']}
    for name in s.NAMES:
        term = proofs[name]
        if name in rule_heads:
            head = rule_heads[name]
            original = bytes.fromhex(term).decode()
            opened = original.replace('c'+str(len(head))+':'+head,'v'+str(len(head))+':'+head)
            auxiliary.extend([['SPLIT_HEAD',name,head,opened.encode().hex()],
                              ['SPLIT_RULES',name,'0','0',term,term]])
        auxiliary.append(['SPLIT_WITNESS',name,'0','0',term])
    rows = []
    abbr = driver.irun.abbrevs
    table = {**abbr.PRIOR,abbr.PIN:abbr.PIN_TYPE}
    registered = {n:[proofs[k] for k in trio] for n,trio in s.REGISTRY.items()}
    for label,u,*fields in records(units,table):
        row = [label.replace('NEXT_','SPLIT_'),u,*fields]
        rows.append(row)
        if row[0] == 'SPLIT_UNITS':
            row.extend(sorted(prior+units[:units.index(u)+1]))
        elif row[0] == 'SPLIT_LOADING':
            if u in registered:
                rows.append(['SPLIT_REGISTER',u,*registered[u]])
            elif u == s.AUDITOR:
                rows.extend([*output,*auxiliary,['SPLIT_COMPLETE']])
            elif u == s.TERMINAL:
                rows.append(['SPLIT_END'])
    audit = driver.audit_records(old,new,plan,deepcopy(rows),prior,units)
    return old,new,registered,rows,output,auxiliary,json.loads(s.encoded(audit))


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.previous = r.prior_checker()
        cls.decoder = cls.previous.prior_checker()
        cls.irun = cls.decoder.prior_checker().base
        cls.lfp = cls.irun.prior_checker()
        cls.prior = s.preview_prefix()
        cls.plan,cls.files,cls.units,cls.opens,cls.block = s.recipe(cls.prior)
        cls.original = {n.lower()+'.ml':cls.files[n.lower()+'.ml'] for n in cls.units[1:-2]}
        cls.old,cls.new,cls.registered,cls.trace,cls.out,cls.aux,cls.audit = sample(
            cls.plan,cls.units,cls.prior)

    def test_retry_chain(self):
        self.assertEqual(self.previous.BUILD.name,'hol-rows-1002-1128-v3')
        self.assertEqual(self.previous.DRIVER.name,'hol_knot_history_retry.py')
        self.assertEqual(self.previous.PRIOR.name,'hol-rows-716-1001-v3')
        self.assertEqual(self.decoder.DRIVER.name,'hol_knot_decoder_retry.py')
        self.assertEqual(self.decoder.controls.V2_OBSERVER_SHA,s.d.OBSERVER_SHA)
        self.assertEqual(self.previous.h.OBSERVER_SHA,s.h.OBSERVER_SHA)

    def test_receipt_policy(self):
        """Exercise the real receipt reader on tiny, synthetic files. No commands run."""
        from tempfile import TemporaryDirectory
        evidence = self.lfp.knot.hol_evidence
        names = sorted([self.lfp.ext.s2.BOOTSTRAP,'Dynlink','Std_exit'])
        metadata = ('Globals defined:\n'+
                    '\n'.join("\tcompilation unit "+chr(96)+n+"'" for n in names)+
                    '\nImported units:\n'+''.join('\t'+'-'*32+'\t'+n+'\n' for n in names))
        base = None if r.HERE.parent.name == 'evidence' else r.HERE
        with TemporaryDirectory(dir=base) as tmp:
            root = Path(tmp).resolve()
            exe = root/'fixture'
            exe.write_bytes(b'non-executable test input')
            original = {str(exe):s.digest(exe.read_bytes())}
            records,result = [],dict(commands=[],inputs=original.copy(),baseline_units=names)
            for i,label in enumerate(['compile_A','link','ocamlobjinfo','ocamlrun']):
                folder = root/'evidence'/str(i)
                folder.mkdir(parents=True)
                policy = dict(timeout_seconds=[90,90,30,3600][i],sampling_seconds=0.1,
                              rss_cap_bytes=2**30,reserve_bytes=7*2**30)
                rec = dict(command=[str(exe),label],cwd=str(root),policy=policy,
                           runner_sha256=self.decoder.PARALLEL_SHA,inputs=result['inputs'].copy(),
                           executable=dict(path=str(exe),sha256=original[str(exe)]),expected_outputs=[],
                           outputs={},exit_code=0,failure=None,status='command_passed_not_proof_accepted',
                           sampled_peak_group_rss_bytes=2**30,minimum_headroom_bytes=7*2**30,
                           full_port_complete=False,proof_acceptance=False)
                if i<2:
                    out = root/('output-'+str(i))
                    out.write_text(label)
                    rec['expected_outputs'].append(str(out))
                    rec['outputs'][str(out)] = s.digest(out.read_bytes())
                    result['inputs'].update(rec['outputs'])
                (folder/'admission.json').write_bytes(s.encoded(dict(effective_headroom_bytes=8*2**30)))
                (folder/'command.log').write_text(metadata if i==2 else label)
                for leaf in ('samples.jsonl','final-memory.json'):
                    (folder/leaf).write_text('{}\n')
                records.append((label,folder,rec))
                result['commands'].append(None)
            def save(i):
                label,folder,rec = records[i]
                (folder/'request.json').write_bytes(s.encoded(rec))
                files = {p.name:s.digest(p.read_bytes()) for p in folder.iterdir() if p.name!='receipt.json'}
                (folder/'receipt.json').write_bytes(s.encoded(dict(rec,evidence_files=files)))
                result['commands'][i] = evidence.command_record(label,folder,rec)
            for i in range(4):
                save(i)
            log = records[-1][1]/'command.log'
            checked = dict(commands=4,runtime_log_sha256=s.digest(log.read_bytes()))
            def check():
                return r.receipts(self.lfp,root,result,checked,4)
            self.assertEqual(check(),log)
            with self.assertRaisesRegex(ValueError,'wrong resources ocamlrun'):
                self.lfp.receipts(root,result,checked,4)
            for i,field,value in [(0,'timeout_seconds',91),(1,'timeout_seconds',3600),
                                  (2,'timeout_seconds',90),(3,'timeout_seconds',2400),
                                  (3,'timeout_seconds',3600.0),(3,'timeout_seconds',3601),
                                  (3,'rss_cap_bytes',2**31),(3,'reserve_bytes',6*2**30),
                                  (3,'sampling_seconds',0.2)]:
                with patch.dict(records[i][2]['policy'],{field:value}),self.subTest(i=i,value=value):
                    save(i)
                    with self.assertRaisesRegex(ValueError,'wrong resources'):
                        check()
                    if value==2400:
                        self.assertEqual(self.lfp.receipts(root,result,checked,4),log)
                save(i)
            for i,field,value in [(0,'runner_sha256','0'*64),(1,'minimum_headroom_bytes',7*2**30-1),
                                  (2,'inputs',original),(3,'sampled_peak_group_rss_bytes',2**30+1),
                                  (3,'proof_acceptance',True),(3,'full_port_complete',True)]:
                with patch.dict(records[i][2],{field:value}),self.subTest(field=field):
                    save(i)
                    with self.assertRaises(ValueError):
                        check()
                save(i)
            with patch.dict(result['commands'][-1],label='other'),self.assertRaises(ValueError):
                check()
            self.assertEqual(check(),log)
            log.write_bytes(b'tampered')
            with self.assertRaisesRegex(ValueError,'evidence hash'):
                check()


    def test_static(self):
        want = driver.static_preview()
        got = s.source_fixture()
        self.assertEqual({k:got[k] for k in want},want)
        self.assertEqual(got['source_bytes'],1378455)
        self.assertEqual(got['plan_inputs'],678)
        for key in ('component_replay_accepted','predecessor_checked','proof_acceptance','full_port_complete'):
            self.assertIs(got[key],False)
        self.assertEqual(got['expected_new_constants'],194)
        self.assertEqual(got['expected_new_definitions'],192)
        self.assertEqual(got['expected_abbreviation_snapshots'],226)
        self.assertEqual(got['expected_new_types'],{s.TYPE:0})

    def test_schedule(self):
        plan,files,units,opens = driver.selection(self.prior,{})
        self.assertEqual(plan,self.plan)
        self.assertEqual(files,{n:v for n,v in self.files.items() if n!='knot-plan.json'})
        self.assertEqual(units,self.units)
        self.assertEqual(list(opens.items()),list(self.opens.items()))
        self.assertEqual(self.block,driver.split.continuation(plan,units))
        self.assertEqual([x['order'] for x in plan['ordered_sources'] if s.ARITH in opens[x['unit']]],
                         list(s.ARITH_ROWS))
        jobs = r.schedule(dict(commands=templates()),units,opens)
        expected = driver.long_schedule(r.BUILD,templates(),units,opens)
        self.assertEqual(jobs,[(x['label'],x['command'],set(x['outputs'])) for x in expected])
        self.assertEqual(len(jobs),114)
        with self.assertRaises(ValueError):
            r.schedule(dict(commands=templates()),units[1:],opens)

    def test_registry(self):
        rows = s.d.archive()
        for bad in (self.prior[1:],self.prior[:-1],[*self.prior,s.ARITH],self.prior[::-1],
                    [n for n in self.prior if n not in (s.ARITH_BASE,)],
                    [n for n in self.prior if n not in s.h.history.DEFERRED]):
            with self.assertRaises(ValueError):
                s.prerequisites(bad,rows)
        bad = self.prior.copy()
        a,b = [bad.index(x) for x in s.h.history.DEFERRED[:2]]
        bad[a],bad[b] = bad[b],bad[a]
        with self.assertRaises(ValueError):
            s.prerequisites(bad,rows)

    def test_tactics(self):
        changes = s.changes()
        self.assertEqual(changes['source_changes'],5)
        self.assertEqual(len(changes['tactic_changes']),8)
        for i in s.FIXES:
            row = self.plan['ordered_sources'][i-s.FIRST]
            leaf = row['unit'].lower()+'.ml'
            data = s.d.catalog.base.local(row['source']['path']).read_bytes()
            body = self.files[leaf]
            self.assertNotEqual(data,body)
            for text in (data,body+b' '):
                with self.assertRaisesRegex(ValueError,'staged file'):
                    s.source_review(self.plan,{**self.original,leaf:text})
            self.assertEqual(re.findall(rb'\x60[^\x60]*\x60',body),re.findall(rb'\x60[^\x60]*\x60',data))
            self.assertEqual(body,s.staged(i,data))
            with self.assertRaises(ValueError):
                s.staged(i,data+b' ')

    def test_source_statements(self):
        for key in ('expected_type_bindings','expected_inductive_bindings',
                    'expected_exact_exports','expected_exact_declaration_bindings'):
            plan = deepcopy(self.plan)
            value = plan[key][-1]
            value['quotation'] += ' '
            value['quotation_sha256'] = s.digest(value['quotation'].encode())
            with self.assertRaises(ValueError):
                s.source_review(plan,self.original)
        with self.assertRaises(ValueError):
            s.source_review(dict(self.plan,inputs={}),self.original)
        with self.assertRaises(ValueError):
            s.continuation(self.units[::-1])

    def test_independent_relations(self):
        for i,(_,head,_,_) in s.RELATIONS.items():
            sig,body,claims = driver.irun.audit.relation(i)
            expected = r.math.relation(i,head)
            self.assertEqual(expected,(sig,_alpha(body),tuple(map(_alpha,claims))))
        self.assertEqual(list(self.registered),list(s.REGISTRY))
        self.assertEqual(len(self.aux),17)
        self.assertEqual(len(self.audit['auxiliary_witnesses']),11)

    def test_typed_replay(self):
        def check(events,audit=self.audit):
            return r.math.mathematical_review(s,self.old,self.new,self.plan,audit,
                    dict(exports=780,declarations=187,renamings=1),self.registered,deque(events))
        output = self.out+self.aux
        result = check(output)
        self.assertEqual(result['bodies'],dict(new_definition=133,new_recursive_definition=54))
        self.assertEqual(len(result['auxiliary_witness_sha256']),11)
        self.assertEqual(result['checked_constructor_alias'],'_500')
        for tag in ('SPLIT_RENAME','SPLIT_HEAD','SPLIT_DECLARATION','SPLIT_EXPORT'):
            bad = deepcopy(output)
            event = next(x for x in bad if x[0] == tag)
            event[-1] = '00'
            with self.assertRaises(ValueError):
                check(bad)
        for field in ('registrations','ordinary_registrations','combined_registrations',
                      'witnesses','auxiliary_witnesses','abbreviations'):
            with self.assertRaises(ValueError):
                check(output,{**self.audit,field:{}})

    def test_projection_bijection(self):
        def producer(rows):
            return driver.audit_records(self.old,self.new,self.plan,deepcopy(rows),self.prior,self.units)
        def reviewer(rows):
            return r.math.mathematical_review(s,self.old,self.new,self.plan,self.audit,
                    dict(exports=780,declarations=187,renamings=1),self.registered,deque(rows))
        self.assertEqual(reviewer(self.out+self.aux)['generated_type_maps'],
                         {driver.PROJECTION:{'?41':'?44','?42':'?43'}})
        with self.assertRaises(ValueError):
            driver.split.audit_records(self.old,self.new,self.plan,deepcopy(self.trace),self.prior,self.units)
        # Fresh names must be exact, distinct, exhaustive and reversible. The
        # two projection binders can have different list element types.
        for a,b in [('?41,?42','?43,?44'),('?41,?42','?44,?44'),('?41,?42','?41,?43'),
                    ('?41,?41','?44,?43'),('?42,?41','?43,?44'),('?41','?44'),
                    ('?41,?42,?45','?44,?43,?46'),('?41,A','?44,?43')]:
            for check,trace in ((producer,self.trace),(reviewer,self.out+self.aux)):
                bad = deepcopy(trace)
                row, = [item for item in bad if item[0] == 'SPLIT_RENAME']
                row[2:4] = [a,b]
                with self.subTest(a=a,b=b,checker=check.__name__),self.assertRaises(ValueError):
                    check(bad)
        for check,trace in ((producer,self.trace),(reviewer,self.out+self.aux)):
            bad = [row for row in trace if row[0] != 'SPLIT_RENAME']
            with self.assertRaises(ValueError):
                check(bad)
        # Even a consistent map cannot change the concrete reader or merge the two types.
        first,second = ('var','?41'),('var','?42')
        for body in (r.math.projection(first,first),r.math.projection(second,second),('c','T',BOOL)):
            with self.assertRaises(ValueError):
                r.math.check_projection(_alpha(body),{'?41':'?44','?42':'?43'})

    def test_auxiliary_integrity(self):
        def verify(events=self.aux,registered=self.registered,new=self.new):
            return r.math.auxiliary(s,self.old,new,self.plan,registered,deque(events))
        self.assertEqual(list(verify()[1]),s.NAMES)
        for index in range(len(self.aux)):
            with self.subTest(event=index),self.assertRaises(ValueError):
                verify(self.aux[:index]+self.aux[index+1:])
            bad = deepcopy(self.aux)
            bad[index][-1] = '00'
            with self.subTest(wrong=index),self.assertRaises(ValueError):
                verify(bad)
        for name in self.registered:
            with self.assertRaises(ValueError):
                verify(registered={**self.registered,name:self.registered[name][::-1]})
        for head in ['_500',s.CONSTRUCTOR,*s.HEADS]:
            bad = deepcopy(self.new)
            row = next(x for x in bad['terms']['DEFINITION'] if x['alpha'][1][2][1] == head)
            row['alpha'] = (*row['alpha'][:2],('c','T',BOOL))
            with self.assertRaises(ValueError):
                verify(new=bad)
        for field in ('AXIOM','REWRITE','DEFINITION'):
            bad = deepcopy(self.new)
            bad['terms'][field].append({})
            with self.assertRaises(ValueError):
                verify(new=bad)
        bad = dict(self.new,constant_rows=self.new['constant_rows'][1::-1]+self.new['constant_rows'][2:])
        with self.assertRaises(ValueError):
            verify(new=bad)

    def test_command_inventory(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import Mock
        base = None if r.HERE.parent.name == 'evidence' else r.HERE
        with TemporaryDirectory(dir=base) as directory,ExitStack() as stack:
            prior,build,folder,here = [Path(directory).resolve()/n for n in ('old','new','records','current')]
            for p in (prior,build,folder,here):
                p.mkdir()
            for leaf in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
                (folder/leaf).write_bytes(leaf.encode())
            _,driver_pin = r.checker_pins(self.previous)
            stack.enter_context(patch.multiple(r,PRIOR=prior,BUILD=build,FOLDER=folder,HERE=here,
                                                OLD=folder/'component-review.json',
                                                RESULT1128='c'*64,REV1128='d'*64))
            old = {}
            driver.previous.controls(old)
            arith = s.ARITH_BASE.lower()+'.ml'
            old[str(r.CLOUD/arith)] = old[str(prior/arith)] = s.BASE_ARITH_PIN
            old[str(prior/self.decoder.ext.BOOT)] = 'previous bootstrap'
            old[str(prior/'knot-plan.json')] = 'previous plan'
            loaded = ['Sample_'+str(i) for i in range(1156)]+s.PREVIOUS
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
                return r.inventory(self.previous,self.decoder,self.lfp,previous,prior/'command.log',
                                   saved,self.plan,files,driver_pin)
            expected = inventory()
            for path in self.previous.PINS:
                with patch.dict(old,{str(path):'0'*64}),self.subTest(path=path),self.assertRaises(ValueError):
                    inventory()
            bound = {}
            driver.selection(self.prior,bound)
            self.assertTrue(bound.items() <= expected.items())
            for i,u in enumerate(loaded):
                for ext in ('.cmi','.cmo'):
                    name = u.lower()+ext
                    self.assertEqual(expected[str(build/name)],name)
                    self.assertEqual(str(prior/name) in expected,i>=1025)
            with patch.dict(old,{str(prior/arith):'wrong'}),self.assertRaisesRegex(ValueError,'arithmetic'):
                inventory()
            jobs = r.schedule(previous,self.units,self.opens)
            commands,inputs = [],expected.copy()
            for label,args,outs in jobs:
                outputs = {k:'3'*64 for k in outs}
                commands.append(dict(label=label,command=args,outputs=outputs,runner_sha256=self.decoder.PARALLEL_SHA))
                inputs.update(outputs)
            def save(path,data):
                path.write_bytes(s.encoded(data))
                return s.digest(path.read_bytes())
            origins,args = r.lineage(self.previous,self.decoder,self.irun,self.lfp)
            common = dict(first=1129,last=1350,audit_sha256=save(build/'knot-audit.json',self.audit),
                          full_port_complete=False,proof_acceptance=False,**origins)
            result = dict(**common,commands=commands,inputs=inputs,baseline_units=previous['baseline_units'],
                          loaded_units=loaded+self.units,stage3_review_sha256=previous['stage3_review_sha256'],
                          status='knot_mathematical_replay_passed_pending_review')
            summary = dict(**common,commands=114,sources=222,registered_units=1811,exports=780,
                           declarations=187,new_types={s.TYPE:0},new_constants=194,new_definitions=192,
                           type_witnesses=2,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=1,
                           runtime_log_sha256='1'*64,**driver.summary())
            monitor = Mock(DRIVER='verification/cloud/'+r.DRIVER.name)
            monitor.verify.side_effect = lambda argv:dict(wait_status=0,exit_code=0,signal=None,
                                                          result_sha256=summary['result_sha256'])
            stack.enter_context(patch.object(r,'receipts',return_value=build/'synthetic.log'))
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
        self.assertEqual(set(driver.PROTOCOL),set((*s.d.PREFIXES,'HISTORY_','SPLIT_')))
        def events(lines):
            return r.protocol(BytesIO(('\n'.join(lines)+'\n').encode()))
        before = ['LFP_BEGIN','IRUN_BEGIN','DECODER_BEGIN','HISTORY_BEGIN',
                  *['\t'.join([k,s.h.TERMINAL,*fields]) for k,_,*fields in self.trace[:4]],
                  'CLOUD_STAGE2_STATE_END\tHISTORY\t3\t2715\t34\t83\t2875']
        rows = ['\t'.join(row) for row in self.trace]
        stream = events([*before,'SPLIT_BEGIN',*rows])
        state,names = r.boundary(events(before),stream)
        self.assertEqual(state,[before[-1]])
        def check(stream):
            return r.observer_rows(stream,names,self.prior,self.units)
        regs,output = check(stream)
        self.assertEqual(regs,self.registered)
        self.assertEqual(list(output),self.out+self.aux)
        for bad in (before[:-1],before+['trailing'],before+['SPLIT_BEGIN'],before+['SPLIT_REGISTER'],
                    before+['CLOUD_STAGE2_STATE_END\tDECODER\t0'],['Exception: failed']+before):
            with self.subTest(last=bad[-1]),self.assertRaises(ValueError):
                altered = events(bad+['SPLIT_BEGIN',*rows])
                r.boundary(events(before),altered)
                check(altered)
        for tag in ('SPLIT_REGISTER','SPLIT_LOADING','HABS_END','SPLIT_UNITS','SPLIT_END','SPLIT_COMPLETE'):
            idx = next(i for i,r0 in enumerate(self.trace) if r0[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                check(iter(rows[:idx]+rows[idx+1:]))
        with self.assertRaises(ValueError):
            check(iter(rows[:2]+[rows[2]+'00']+rows[3:]))

    def test_control_pins(self):
        monitor,pin = r.checker_pins(self.previous)
        self.assertEqual(pin,s.digest(r.DRIVER.read_bytes()))
        self.assertEqual(monitor.DRIVER,'verification/cloud/'+r.DRIVER.name)
        with patch.object(r,'REV1128',None),self.assertRaisesRegex(ValueError,'unverified'):
            r.review()
        with patch.object(r,'DRIVER_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'template'):
            r.checker_pins(self.previous)
        with patch.object(r,'PREVIOUS_TEMPLATE','1'*64),self.assertRaisesRegex(ValueError,'reviewer'):
            r.prior_checker()

    def test_summary_and_lineage(self):
        with ExitStack() as stack:
            for pair,last in (((self.decoder,driver.previous.previous,driver.previous.previous.base),715),
                              ((self.previous,driver.previous),1001),((r,driver),1128)):
                for module in pair:
                    stack.enter_context(patch.multiple(module,**{'RESULT'+str(last):'a'*64,'REV'+str(last):'b'*64}))
            keys,args = r.lineage(self.previous,self.decoder,self.irun,self.lfp)
            paths = [(Path(path),pin) for path,pin in zip(args[1::3],args[2::3],strict=True)]
            self.assertEqual(keys,driver.lineage(paths,r.REV1128))
            self.assertEqual(len(keys),17)
        summary = dict(first=1129,last=1350,sources=222,commands=114,registered_units=1811,
                    exports=780,declarations=187,new_types={s.TYPE:0},new_constants=194,new_definitions=192,
                    type_witnesses=2,audit_reproduced=True,plan_sha256=s.PLAN_SHA,renamings=1,
                    result_sha256='a'*64,audit_sha256='b'*64,runtime_log_sha256='c'*64,
                    full_port_complete=False,proof_acceptance=False,**keys,**driver.summary())
        r.check_summary(summary,keys)
        for k,v in [('new_types',{}),('type_witnesses',0),('inductive_relations',s.HEADS[::-1]),
                    ('relation_witnesses',11),('statements_changed',False),('source_changes',3),
                    ('registered_units',1810),('deferred_orders',[603]),('new_definitions',187),
                    ('new_constants',192),('first',1128),('extra',1),('knot1128_review_sha256','1'*64)]:
            with self.subTest(key=k),self.assertRaises(ValueError):
                r.check_summary({**summary,k:v},keys)


if __name__ == '__main__':
    unittest.main()
