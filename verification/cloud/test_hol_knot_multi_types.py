"""Closed synthetic encodings only. No HOL process or accepted proofs."""
import copy
import unittest

import hol_knot_multi_types as multi
from hol_stage2_inductives import _all, _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL
from test_hol_knot_next_types import encode, select
import hol_knot_extension as ext


def staged(first,last):
    plan = select(first,last)
    files = {r['unit'].lower()+'.ml':ext.stage_source(r) for r in plan['ordered_sources']}
    ext.wildcards.stage(plan,files)
    return plan


def fixture():
    t = ('var','A')
    types = dict(fun=2,option=1,prod=2,list=1,bool=0,num=0,kexpr=0)
    constants = {'!':_fun(_fun(t,BOOL),BOOL), '=':_fun(t,t,BOOL)}
    records = []
    for name, (_,head,arity,width,_) in multi.SPECS.items():
        def encode_equation(start, other=False):
            args = []
            schema = multi.scheme(head,[('var','?'+str(start+j)) for j in range(width)])
            current = schema
            for index in range(arity):
                domain,current = current[2]
                args.append(('v','p'+str(index),domain))
            left = _app(('c',head,schema),*args)
            # This artificial reflexivity is a type/shape fixture only. The
            # full registry body check always belongs to the ordinary audit.
            rhs = _app(('c','other_'+head,schema),*args) if other else left
            return encode(_all(args,_eq(current,left,rhs))).encode().hex(),schema
        source,_ = encode_equation(1)
        target,constants[head] = encode_equation(11)
        constants['other_'+head] = constants[head]
        records += [['NEXT_MULTI_PARSE',name,source],
                    ['NEXT_DECLARATION',name,'0','0',target,target]]
    return records, dict(constants=constants,types=types)


class MultiTypes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = staged(111,138)

    def test_original_quotations_and_unchanged_path(self):
        saved = copy.deepcopy(self.plan)
        updated = multi.render(self.plan)
        self.assertEqual(self.plan,saved)
        self.assertEqual(updated.count(b'NEXT_MULTI_PARSE'),1)
        self.assertEqual(updated.count(b'NEXT_OPEN_SITE'),1)
        old = select(111,120)
        self.assertEqual(multi.render(old),multi.site.render(old))
        self.assertEqual(multi.verify([],{},old),([],[]))
        self.assertEqual(multi.selected(staged(121,121)),list(multi.SPECS)[:1])
        saved['expected_exact_declaration_bindings'][42]['quotation'] += ' '
        with self.assertRaises(ValueError):
            multi.render(saved)

    def test_exact_bijections_and_ordinary_records(self):
        records,state = fixture()
        ordinary,maps = multi.verify(records,state,self.plan)
        self.assertEqual(ordinary,records[1::2])
        self.assertEqual([len(m['mapping']) for m in maps],[2,3,2])
        for k,m in enumerate(maps):
            self.assertEqual(m['raw'],records[2*k][2])
            self.assertEqual(m['mapping']['?1'],'?11')
            self.assertEqual(m['mapping']['?2'],'?12')

    def test_reject_copied_or_partially_shared_fresh_parse(self):
        records,state = fixture()
        for pos in range(0,len(records),2):
            raw = records[pos][2]
            shared = raw.replace(b'v2:?1'.hex(),b'v3:?11'.hex())
            self.assertNotEqual(raw,shared)
            for copied in (records[pos+1][5],shared):
                changed = copy.deepcopy(records)
                changed[pos][2] = copied
                with self.assertRaisesRegex(ValueError,'independent fresh type names'):
                    multi.verify(changed,state,self.plan)

    def test_reject_missing_duplicate_reordered_and_changed(self):
        records,state = fixture()
        corrupt = [records[:2]+records,records[2:]+records[:2],records[:-1]]
        for pos in range(0,len(records),2):
            corrupt.append(records[:pos]+records[pos+1:])
            for old,new in [(b'v2:?2',b'v2:?1'),(b'v2:?1',b'v2:AA'),(b'v2:?1',b't4:bool[]')]:
                altered = copy.deepcopy(records)
                altered[pos][2] = altered[pos][2].replace(old.hex(),new.hex())
                corrupt.append(altered)
            altered = copy.deepcopy(records)
            altered[pos+1][3] = '1'
            corrupt.append(altered)
            changed = copy.deepcopy(records)
            head = multi.SPECS[changed[pos][1]][1]
            old = f'c{len(head)}:{head}'.encode()
            new = f'c{len(head)+6}:other_{head}'.encode()
            left,tail = bytes.fromhex(changed[pos+1][5]).rsplit(old,1)
            changed[pos+1][4] = changed[pos+1][5] = (left+new+tail).hex()
            corrupt.append(changed)
        for bad in corrupt:
            with self.assertRaises(ValueError):
                multi.verify(bad,state,self.plan)
        first = next(iter(multi.SPECS.values()))[1]
        state['constants'][first] = multi.scheme(first,[('var','A'),('var','B')])
        with self.assertRaisesRegex(ValueError,'specialized theorem'):
            multi.verify(records,state,self.plan)


if __name__ == '__main__':
    unittest.main()
