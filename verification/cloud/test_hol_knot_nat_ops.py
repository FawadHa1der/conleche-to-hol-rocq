"""Exercise the two exact source equations with fresh encodings, without running HOL."""
import copy
import hashlib
from pathlib import Path
import unittest

import hol_knot_nat_ops as ops
from hol_stage2_inductives import _all, _app, _eq, _fun
from hol_stage2_linux_audit_v1 import BOOL
from test_hol_knot_abbrevs import select
from test_hol_knot_next_types import encode


def equation(index,start,error=False):
    # Independent left and right terms from the two original equations.
    a,b,c,d = [('var','?'+str(start+i)) for i in range(4)]
    if index == 2:
        c,d = a,c
    args = [('v','app',_fun(a,b,c)), ('v','value',_fun(d,a)),
            ('v','c',d), ('v','x',b)]
    first = _fun(_fun(a,b,c),_fun(d,a),d,b,c)
    app,value,key,x = args
    if index == 1:
        head = ('c','source_natOp1',first)
        lhs = _app(head,*args)
        rhs = _app(app,_app(value,key),x)
        if error:
            rhs = lhs
    else:
        y = ('v','y',b)
        head = ('c','source_natOp2',_fun(_fun(a,b,a),_fun(d,a),d,b,b,a))
        args.append(y)
        lhs = _app(head,*args)
        inner = _app(('c','source_natOp1',first),app,value,key,y if error else x)
        rhs = _app(app,inner,x if error else y)
    return encode(_all(args,_eq(c,lhs,rhs))).encode().hex(),head[2]


def fixture(tag='NAT_',error=False):
    a = ('var','A')
    constants = {'!':_fun(_fun(a,BOOL),BOOL),'=':_fun(a,a,BOOL)}
    rows = []
    for i,name in enumerate(ops.SPECS,1):
        src,_ = equation(i,10*i,error==i)
        dst,constants[ops.SPECS[name][0]] = equation(i,50+10*i,error==i)
        rows += [[tag+'MULTI_PARSE',name,src],[tag+'DECLARATION',name,'0','0',dst,dst]]
    return rows,dict(types=dict(bool=0,fun=2),constants=constants)


class NatOps(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(287,355)

    def test_reuse_pins(self):
        inputs = {}
        ops.bind(inputs)
        self.assertEqual(len(inputs),3)
        for name,value in inputs.items():
            self.assertEqual(value, hashlib.sha256(Path(name).read_bytes()).hexdigest())
            with self.assertRaises(ValueError):
                ops.bind({name:'0'*64})

    def test_source_selection(self):
        for last, exports, definitions in ((287,7,3),(355,294,26),(386,465,30),(567,1104,133)):
            plan = self.plan if last==355 else select(287,last)
            before = copy.deepcopy(plan)
            auditor = ops.render(plan)
            self.assertEqual(auditor.count(b'NAT_MULTI_PARSE'),1)
            self.assertEqual(auditor.count(b'NAT_COMPLETE'),1)
            self.assertNotIn(b'PINS_PIN_PARSE',auditor)
            self.assertIn(b'if scheme actual <> get_const_type head',auditor)
            self.assertIn(b'aconv (inst reverse renamed) parsed',auditor)
            self.assertEqual((len(plan['expected_exact_exports']),
                              len(plan['expected_exact_declaration_bindings'])),(exports,definitions))
            self.assertEqual(before,plan)
        altered = copy.deepcopy(self.plan)
        first = altered['expected_exact_declaration_bindings'][0]
        first['quotation'] += ' '
        first['quotation_sha256'] = hashlib.sha256(first['quotation'].encode()).hexdigest()
        with self.assertRaisesRegex(ValueError,'quotation'):
            ops.render(altered)
        for tag in ('', 'NAT', 'bad_', 'NAT_"'):
            with self.assertRaises(ValueError):
                ops.render(self.plan,tag)

    def test_closed_equations(self):
        for tag in ('NAT_', 'POST_'):
            records,state = fixture(tag)
            original = copy.deepcopy(records)
            ordinary,maps = ops.verify(records,state,self.plan,tag)
            self.assertEqual(records,original)
            self.assertEqual(ordinary,records[1::2])
            self.assertEqual([len(m['mapping']) for m in maps],[4,3])
            self.assertEqual(maps[0]['mapping'],{'?10':'?60','?11':'?61','?12':'?62','?13':'?63'})
            self.assertEqual(maps[1]['mapping'],{'?20':'?70','?21':'?71','?22':'?72'})

    def test_incomplete_or_changed_propositions(self):
        rows,state = fixture()
        for bad in (rows[1:], rows[2:]+rows[:2], rows[:-1], rows*2, rows+[rows[-2]]):
            with self.assertRaises(ValueError):
                ops.verify(bad,state,self.plan)
        for pos in (0,2):
            for field in (2,3):
                altered = copy.deepcopy(rows)
                altered[pos+1][field] = '1'
                with self.assertRaisesRegex(ValueError,'misplaced'):
                    ops.verify(altered,state,self.plan)
            altered = copy.deepcopy(rows)
            altered[pos+1][4] = rows[pos][2]
            with self.assertRaisesRegex(ValueError,'changed operation'):
                ops.verify(altered,state,self.plan)
            # Both sides of the transcript agree but the pinned source disagrees.
            altered,changed = fixture(error=1+pos//2)
            with self.assertRaisesRegex(ValueError,'wrong operation body'):
                ops.verify(altered,changed,self.plan)

    def test_wrong_type_or_instance(self):
        rows,state = fixture()
        for pos in (0,2):
            start = 10+5*pos
            raw = rows[pos][2]
            old = ('v3:?'+str(start)).encode().hex()
            for wrong in (b't4:bool[]',b'v1:A',('v3:?'+str(start+1)).encode(),
                          ('v3:?'+str(start+50)).encode()):
                changed = copy.deepcopy(rows)
                changed[pos][2] = raw.replace(old,wrong.hex())
                self.assertNotEqual(changed,rows)
                with self.assertRaises(ValueError):
                    ops.verify(changed,state,self.plan)
            changed = copy.deepcopy(rows)
            changed[pos][2] = rows[pos+1][5]
            with self.assertRaisesRegex(ValueError,'independent'):
                ops.verify(changed,state,self.plan)
            altered = copy.deepcopy(state)
            altered['constants'][ops.SPECS[rows[pos][1]][0]] = equation(1+pos//2,80)[1]
            with self.assertRaisesRegex(ValueError,'specialized'):
                ops.verify(rows,altered,self.plan)


if __name__ == '__main__':
    unittest.main()
