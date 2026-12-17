"""Source planning and adversarial protocol fixtures only. No HOL execution."""
import copy
import hashlib
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from hol_stage2_inductives import _app, _bind, _eq, _fun
from hol_stage2_linux_audit_v1 import _alpha
import hol_knot_nat_segment as segment
from test_hol_knot_abbrevs import records, state
from test_hol_knot_nat_ops import fixture as operation_rows
from test_hol_knot_next_types import encode


def prior():
    rows = json.loads(segment.pins.sources.PLAN.read_bytes())['ordered_units']
    needed = {n for row in rows[286:355] for n in row['dependency_units']}
    prior = {row['unit'] for row in rows[:286]} | (needed - {r['unit'] for r in rows})
    return sorted(prior) + [segment.post.AUDITOR,segment.post.TERMINAL]


def primitive(index):
    """Construct closed primitive equations independently of the declaration decoder."""
    a,b,c,d = [('var','?'+str(50 + 10*index + i)) for i in range(4)]
    if index == 2:
        c,d = a,c
    app = ('v','f',_fun(a,b,c))
    value = ('v','g',_fun(d,a))
    key,x,y = ('v','k',d),('v','i',b),('v','j',b)
    unary = ('c','source_natOp1',_fun(app[2],value[2],d,b,c))
    if index == 1:
        head = unary
        rhs = _bind(None,[app,value,key,x],_app(app,_app(value,key),x))
    else:
        head = ('c','source_natOp2',_fun(app[2],value[2],d,b,b,c))
        rhs = _bind(None,[app,value,key,x,y],_app(app,_app(unary,app,value,key,x),y))
    return head[1:],dict(free_variables=0,alpha=_alpha(_eq(head[2],head,rhs)))


def synthetic():
    """Exercise the full ordinary audit with both operation definitions and one sample export."""
    previous = [segment.post.AUDITOR,segment.post.TERMINAL]
    plan,_,units,_ = segment.extension(prior(),{},287)
    plan['expected_exact_declaration_bindings'] = plan['expected_exact_declaration_bindings'][:2]
    export = segment.ops.UNIT+'.SAMPLE'
    plan['expected_exact_exports'] = [dict(name=export,quotation_sha256='test-only')]
    old = state()
    old.update(terms={'AXIOM':[],'DEFINITION':[],'REWRITE':[]},
               constant_rows=list(old['constants'].items()),type_rows=list(old['types'].items()))
    new = copy.deepcopy(old)
    for index in (1,2):
        head,equation = primitive(index)
        new['constants'][head[0]] = head[1]
        new['constant_rows'].insert(0,head)
        new['terms']['DEFINITION'].insert(0,equation)
    table = dict(segment.pins.abbrevs.PRIOR)
    table[segment.pins.abbrevs.PIN] = segment.pins.abbrevs.PIN_TYPE
    operations,_ = operation_rows()
    name,ty = new['constant_rows'][0]
    encoded = encode(_eq(ty,('c',name,ty),('c',name,ty))).encode().hex()
    events = []
    for entry in records(units,table):
        row = [entry[0].replace('NEXT_',segment.TAG),*entry[1:]]
        if row[:2] == ['NAT_LOADING', segment.AUDITOR]:
            events.extend([row,['NAT_EXPORT',export,'0','0',encoded,encoded],*operations,['NAT_COMPLETE']])
        elif row[:2] == ['NAT_LOADING', segment.TERMINAL]:
            events.extend([row,['NAT_END']])
        elif row[0] == 'NAT_UNITS':
            events.append(row + sorted(previous + units[:units.index(row[1])+1]))
        else:
            events.append(row)
    return old,new,plan,events,previous,units


class Segment(unittest.TestCase):
    def test_original_sources_and_controls(self):
        inputs = {}
        plan,files,units,opens = segment.extension(prior(),inputs)
        self.assertEqual((plan['first'],plan['last']),(287,355))
        self.assertEqual((len(files),len(units),len(opens)),(71,71,69))
        self.assertEqual(len(plan['expected_exact_exports']),294)
        self.assertEqual(len(plan['expected_exact_declaration_bindings']),26)
        self.assertFalse(plan['proof_acceptance'] or plan['full_port_complete'])
        for row in plan['ordered_sources']:
            src = row['source']
            key = str(segment.pins.sources.local(src['path']))
            data = files[row['unit'].lower()+'.ml']
            self.assertEqual(inputs[key],src['sha256'])
            self.assertEqual(hashlib.sha256(data).hexdigest(),inputs[key])
        for module in (segment, segment.ops, segment.post, segment.pins, segment.ops.multi):
            self.assertIn(str(Path(module.__file__).resolve()),inputs)
        observer = files[segment.AUDITOR.lower()+'.ml']
        control = segment.continuation(units)
        self.assertEqual(hashlib.sha256(observer).hexdigest(),
                         'b9133e08ea9c23f9cc3b2727118ba390dea39f4be250cec746e847eb60749910')
        self.assertEqual(hashlib.sha256(control).hexdigest(),
                         '54897e4a766ce5c0a88d999f29d3aa1a5967a806d6f8bade3d5e14fb7772ac63')
        self.assertEqual(files[segment.TERMINAL.lower()+'.ml'],b'let () = print_endline "NAT_END"\n')
        self.assertIn(b'NAT_MULTI_PARSE',observer)
        for marker in (b'NAT_BEGIN', b'NAT_UNITS', b'HABS_ROW', b'check_state ()', b'emit_state "NAT"'):
            self.assertIn(marker,control)
        for row in plan['expected_exact_exports'] + plan['expected_exact_declaration_bindings']:
            self.assertIn(json.dumps(row['quotation']).encode(),observer)

    def test_reject_changed_input_and_unreviewed_ranges(self):
        for limit in (286,356,True):
            with self.assertRaises(ValueError):
                segment.extension(prior(),{},limit)
        with self.assertRaises(ValueError):
            segment.extension(prior()[:-1],{})
        with self.assertRaises(ValueError):
            segment.extension(prior(),{str(Path(segment.ops.__file__).resolve()):'0'*64})
        with self.assertRaises(ValueError):
            segment.continuation([segment.ops.UNIT,segment.TERMINAL])

    def test_real_registration_checker_on_synthetic_operations(self):
        inputs = synthetic()
        report = segment.audit_records(*inputs)
        self.assertEqual([len(row['mapping']) for row in report['multi_types']],[4,3])
        self.assertEqual(report['abbreviations']['snapshots'],4)
        self.assertEqual(report['abbreviations']['added'],[])
        self.assertEqual(report['registrations']['new_constants'],2)
        self.assertEqual(report['registrations']['new_definitions'],2)
        self.assertEqual(len(report['declarations']),2)
        self.assertEqual(len(report['exports']),1)
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])

    def test_reject_bad_registration_or_trace(self):
        old,new,plan,events,previous,units = synthetic()
        def check(records,after=new):
            segment.audit_records(old,after,plan,records,previous,units)
        for kind in ('HABS_ROW','HABS_END','NAT_UNITS','NAT_LOADING','NAT_MULTI_PARSE',
                     'NAT_EXPORT','NAT_DECLARATION','NAT_END','NAT_COMPLETE'):
            bad = copy.deepcopy(events)
            bad.pop(next(i for i,row in enumerate(bad) if row[0]==kind))
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                check(bad)
        for kind in ('NAT_EXPORT','NAT_DECLARATION'):
            bad = copy.deepcopy(events)
            next(row for row in bad if row[0]==kind)[2] = '1'
            with self.assertRaises(ValueError):
                check(bad)
        bad = copy.deepcopy(new)
        bad['constant_rows'][:2] = reversed(bad['constant_rows'][:2])
        with self.assertRaisesRegex(ValueError,'constant extension'):
            check(events,bad)
        bad = copy.deepcopy(new)
        bad['terms']['AXIOM'].append({})
        with self.assertRaisesRegex(ValueError,'AXIOM'):
            check(events,bad)
        bad = copy.deepcopy(new)
        term = bad['terms']['DEFINITION'][0]['alpha']
        bad['terms']['DEFINITION'][0]['alpha'] = (term[0],term[1],term[1][2])
        with self.assertRaisesRegex(ValueError,'definition differs'):
            check(events,bad)


class Trace(unittest.TestCase):
    before = ('KNOT_COMPLETE\nNEXT_BEGIN\nHSET_END\nNEXT_END\nPINS_BEGIN\nHABS_END\tBEFORE\t2\n'
              'PINS_END\nPOST_BEGIN\nPOST_LOADING\tA\nPOST_END\n'
              'CLOUD_STAGE2_STATE_END\tPOST\t0\t0\t0\t0\t0\n')
    after = (before + 'NAT_BEGIN\nHABS_END\tBEFORE\t3\nNAT_LOADING\tB\nNAT_UNITS\tB\tA\tB\n'
             'CLOUD_STAGE2_STATE_END\tNAT\t0\t0\t0\t0\t0\n')

    def test_retains_prior_protocol_and_snapshots(self):
        actual = self.after.replace('PINS_END','Tactic timings can differ\nPINS_END')
        with patch.object(segment.knot,'final_state',side_effect=lambda _,label:label):
            old,new,rows = segment.records(self.before,actual)
        self.assertEqual((old,new),('POST','NAT'))
        self.assertEqual(rows,[['HABS_END','BEFORE','3'],['NAT_LOADING','B'],['NAT_UNITS','B','A','B']])

    def test_tampering_and_truncation(self):
        for a,b in (('NEXT_END','NEXT_BAD'),('HABS_END','HABS_BAD'),('PINS_END','PINS_BAD'),
                    ('POST_LOADING','POST_CHANGED'),('NAT_BEGIN','NAT_BEGIN\nNAT_BEGIN'),
                    ('NAT_BEGIN',''),('NAT_BEGIN','trailing noise\nNAT_BEGIN'),
                    ('NAT_LOADING','Fatal error: x'),('NAT_LOADING','Exception: x'),
                    ('NAT_LOADING','NAT_LOADING\x00'),('NAT_LOADING','NAT_LOADING\v')):
            with self.subTest(change=b),patch.object(segment.knot,'final_state',return_value={}):
                with self.assertRaises(ValueError):
                    segment.records(self.before,self.after.replace(a,b))
        for bad in (self.after[:-1],self.after+'extra\n',self.after+'NAT_END\n'):
            with patch.object(segment.knot,'final_state',return_value={}),self.assertRaises(ValueError):
                segment.records(self.before,bad)


if __name__ == '__main__':
    unittest.main()
