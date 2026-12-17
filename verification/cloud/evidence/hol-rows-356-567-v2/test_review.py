"""Small source-only and synthetic checks of the independent LFP reviewer."""
from collections import deque
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import review as r
from hol_stage2_inductives import _type, _app, _all, _eq, _nested, _fun
from hol_knot_types import _schemas


def datum_fixture(wrong_field=False,wrong_order=False):
    _,_,_,[(head,fields)] = _schemas()['source_lfp_datum']
    datum = _type('source_lfp_datum')
    space = _type('recspace',_nested('prod',*fields))
    constants = {head:_fun(*fields,datum),'_mk_source_lfp_datum':_fun(space,datum),
                 '_dest_source_lfp_datum':_fun(datum,space)}
    state = dict(types={'source_lfp_datum':0},constants=constants)
    variables = [('v',f'p{i}',t) for i,t in enumerate(fields)]
    args = list(variables)
    if wrong_order:
        args[0],args[1] = args[1],args[0]
    ctor = _app(('c',head,constants[head]),*args)
    actual = {}
    for i,(name,ty) in enumerate(zip(r.ACCESSORS,fields,strict=True)):
        constants[name] = _fun(datum,ty)
        lhs = _app(('c',name,constants[name]),ctor)
        rhs = variables[9 if wrong_field and i==8 else i]
        actual[name] = r.terms._alpha(_all(variables,_eq(ty,lhs,rhs)))
    return state,actual


class Review(unittest.TestCase):
    def test_source_range(self):
        with patch.object(r,'predecessor',side_effect=AssertionError):
            for last in (356,533,534,567):
                result = r.source_fixture(last)
                n = int(last>=534)
                self.assertEqual(result['type_witnesses'],n*2)
                self.assertEqual(result['sources'],last-355)
                self.assertEqual(result['expected_counts'][3],82+n)
                self.assertFalse(result['component_replay_accepted'] or result['proof_acceptance']
                                 or result['full_port_complete'])
        self.assertEqual(result['expected_counts'],(3,2558,34,83,2718))
        self.assertEqual(result['exports'],810)
        self.assertEqual(result['declarations'],107)
        self.assertEqual(result['plan_sha256'],r.PLAN567)
        self.assertEqual(result['observer_sha256'],r.OBSERVER567)
        self.assertEqual(result['continuation_sha256'],r.CONTROL567)

    def test_tampered_quotation_or_staging(self):
        original = r.sources.select
        def select(*args):
            plan = original(*args)
            x = plan['expected_exact_exports'][0]
            x['quotation'] += ' '
            x['quotation_sha256'] = r.digest(x['quotation'].encode())
            return plan
        with patch.object(r.sources,'select',side_effect=select),self.assertRaisesRegex(ValueError,'quoted'):
            r.source_fixture(356)
        original_review = r.source_review
        def changed(plan,files):
            files[next(iter(files))] += b' '
            original_review(plan,files)
        with patch.object(r,'source_review',side_effect=changed),self.assertRaisesRegex(ValueError,'source'):
            r.source_fixture(356)

    def test_wrong_source_projection(self):
        original = r.sources.select
        def select(*args):
            plan = original(*args)
            item, = (b for b in plan['expected_exact_declaration_bindings'] if b['head']=='source_lfpNames')
            item['quotation'] = item['quotation'][:-1]+'1'
            item['quotation_sha256'] = r.digest(item['quotation'].encode())
            return plan
        with patch.object(r.sources,'select',side_effect=select),self.assertRaisesRegex(ValueError,'projection'):
            r.source_fixture(534)

    def test_projection_equations(self):
        state,projections = datum_fixture()
        r.check_projections(state,projections,1)
        for changes,pattern in [({'wrong_order':True},'constructor'),({'wrong_field':True},'field')]:
            with self.assertRaisesRegex(ValueError,pattern):
                r.check_projections(*datum_fixture(**changes),1)
        with self.assertRaises(ValueError):
            r.check_projections(state,projections,0)
        with self.assertRaises(ValueError):
            r.check_projections(state,dict(list(projections.items())[:-1]),1)
        state['constants']['_mk_source_lfp_datum'] = state['constants']['_dest_source_lfp_datum']
        with self.assertRaisesRegex(ValueError,'datatype'):
            r.check_projections(state,projections,1)

    def test_predecessor_protocol_and_boundary(self):
        from io import BytesIO
        from unittest.mock import Mock
        stream = Mock()
        def read(data):
            stream.open.return_value = BytesIO(data)
            return list(r.protocol(stream))
        rows = ['POST_END','NAT_MULTI_PARSE\tA\t00','NAT_END','HABS_END\tX\t3',
                'CLOUD_STAGE2_STATE_TERM\tNAT\tA','CLOUD_STAGE2_STATE_END\tNAT\t1',
                'LFP_BEGIN','LFP_END','CLOUD_STAGE2_STATE_TERM\tLFP\tB','CLOUD_STAGE2_STATE_END\tLFP\t1']
        data = ('\n'.join(rows)+'\n').encode()
        self.assertEqual(read(data),rows)
        for bad in (data[:-1], data.replace(b'LFP_BEGIN',b'NAT_BEGIN'),data+b'junk\n',
                    b'Fatal error: crash\n'+data,b'Exception: failure\n'+data):
            with self.assertRaises(ValueError):
                read(bad)

    def test_raw_operation_resolution(self):
        from test_hol_knot_nat_ops import fixture
        from test_hol_knot_abbrevs import select
        rows,state = fixture()
        plan = select(287,287)
        plan['expected_exact_exports'] = []
        maps = []
        for i,row in enumerate(rows[::2],1):
            width = 4 if i==1 else 3
            raw_map = {'?'+str(i*10+j):'?'+str(i*10+j+50) for j in range(width)}
            maps.append(dict(name=row[1],mapping=raw_map,raw=row[2]))
        report = [dict(name=m['name'],mapping=m['mapping'],raw_sha256=r.digest(bytes.fromhex(m['raw'])))
                  for m in maps]
        fixture_data = {'component-review.json':dict(audit_sha256='a'*64,multi_types=report),
                        'knot-plan.json':plan,'knot-audit.json':dict(multi_types=maps)}
        with patch.object(r,'read',side_effect=lambda path,pin: fixture_data[path.name]):
            r.prior_equations(rows,state)
            with self.assertRaises(ValueError):
                r.prior_equations(rows[::-1],state)
            report[1]['raw_sha256'] = 'b'*64
            with self.assertRaisesRegex(ValueError,'inherited'):
                r.prior_equations(rows,state)

    def test_ordered_receipt_inputs(self):
        import tempfile
        with tempfile.TemporaryDirectory(dir=r.HERE if r.HERE.parent.name!='evidence' else None) as tmp:
            root = Path(tmp)
            jobs,receipts,inputs = [],[],{'base':'initial'}
            for i,limit in enumerate((90,30,2400)):
                attempt = root/'evidence'/str(i)
                attempt.mkdir(parents=True)
                (attempt/'command.log').write_bytes(b'')
                output = {'out'+str(i):str(i)}
                jobs.append(dict(attempt=str(attempt),outputs=output,cwd=tmp,label=str(i)))
                receipts.append(dict(inputs=inputs.copy(),outputs=output,proof_acceptance=False,
                    full_port_complete=False,evidence_files={'command.log':'log'},
                    policy=dict(rss_cap_bytes=2**30,reserve_bytes=7*2**30,
                                sampling_seconds=0.1,timeout_seconds=limit),
                    sampled_peak_group_rss_bytes=10,minimum_headroom_bytes=10*2**30))
                inputs.update(output)
            result = dict(inputs=inputs,commands=jobs,baseline_units=[])
            def check():
                with patch.object(r.knot.hol_evidence,'verify_command',side_effect=receipts) as verify, \
                     patch.object(r,'read',return_value=dict(effective_headroom_bytes=8*2**30)), \
                     patch.object(r.ext.s2,'linked_units',return_value=[]):
                    value = r.receipts(root,result,dict(commands=3,runtime_log_sha256='log'),3)
                    expected = r.ext.s2.RUNNER_SHA if root == r.PRIOR else r.DRIVERS['linux_job_parallel.py']
                    self.assertEqual([call.args[1] for call in verify.call_args_list], [expected]*3)
                    return value
            with patch.object(r,'PRIOR',root):
                self.assertEqual(check(),root/'evidence'/'2'/'command.log')
            self.assertEqual(check(),root/'evidence'/'2'/'command.log')
            with patch.dict(receipts[0]['inputs'],out1='1'),self.assertRaisesRegex(ValueError,'inputs'):
                check()
            with patch.dict(receipts[2]['inputs'],base='modified'),self.assertRaisesRegex(ValueError,'inputs'):
                check()
            with patch.dict(inputs,out2='modified'),self.assertRaisesRegex(ValueError,'final'):
                check()
            with patch.dict(receipts[0]['policy'],reserve_bytes=0),self.assertRaisesRegex(ValueError,'resources'):
                check()
            (root/'evidence'/'0'/'receipt.json').symlink_to('command.log')
            with self.assertRaisesRegex(ValueError,'aliased'):
                check()

    def test_closed_export_and_failure_modes(self):
        state = dict(types={'bool':0},constants={'T':r.terms.BOOL,'F':r.terms.BOOL},
                     type_rows=[],constant_rows=[],terms={'AXIOM':[],'REWRITE':[],'DEFINITION':[]})
        raw = b'c1:Tt4:bool[]'.hex()
        public = r.terms._public_term(r.terms._term(raw,state['types'],state['constants'],0))
        row = dict(name='U.T',quotation_sha256=r.digest(b'T'))
        plan = dict(expected_exact_exports=[row],expected_exact_declaration_bindings=[],
                    expected_type_witnesses=[],expected_type_bindings=[],first=356,last=356)
        audit = dict(exports=[dict(**row,expected=public,actual=public)],declarations=[],
                     renamings=[],witnesses={},registrations=r.knot.check_delta(state,state,plan,{},{}))
        checked = dict(exports=1,declarations=0,renamings=0,type_witnesses=0,
                       new_types={},new_constants=0,new_definitions=0)
        entry = ['LFP_EXPORT','U.T','0','0',raw,raw]
        def check(rows):
            return r.mathematical_review(state,state,plan,audit,checked,deque(rows))
        self.assertEqual(check([entry])['alpha_renamed_exports'],0)
        for rows in ([],[entry,entry],[entry[:2]+['1']+entry[3:]],
                     [entry[:3]+['1']+entry[4:]],[entry[:-1]+[b'c1:Ft4:bool[]'.hex()]],
                     [['LFP_RENAME','U.T','?2','?3',raw],entry]):
            with self.assertRaises(ValueError):
                check(rows)


if __name__=='__main__':
    unittest.main()
