"""Source and synthetic protocol tests only. No compiler or proof process."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

import hol_knot_final_segment as s
from hol_stage2_inductives import _app, _all, _eq, _bind, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_final_fixture import complete
from test_hol_knot_final import raw
from test_hol_knot_lfp_segment import letter_codes

f = s.final


class Segment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.args = complete()
        cls.prior = cls.args[4]
        cls.plan,cls.files,cls.units,cls.opens = s.extension(cls.prior,{})

    def test_immutable_targets(self):
        plan = s.selection(self.prior,{})
        self.assertEqual(plan,self.plan)
        self.assertEqual(s.history.digest(plan),s.PLAN)
        self.assertEqual(sha256(s.render(plan)).hexdigest(),s.OBSERVER)
        self.assertEqual(sha256(s.continuation(plan,self.units)).hexdigest(),s.CONTINUATION)
        self.assertEqual(self.opens,dict.fromkeys(self.units[:-2],[]))
        self.assertEqual(len(self.units),15)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            for name,data in self.files.items():
                (root/name).write_bytes(data)
            s.staged_bindings(root,plan)
            for unit in (f.UNIT,s.AUDITOR,s.TERMINAL):
                path = root/(unit.lower()+'.ml')
                start = path.read_bytes()
                path.write_bytes(start + b'\n')
                with self.subTest(unit=unit),self.assertRaises(ValueError):
                    s.staged_bindings(root,plan)
                path.write_bytes(start)

    def test_reject_changed_claim_or_origin(self):
        for key in ('expected_exact_exports','expected_exact_declaration_bindings','expected_type_bindings',
                    'expected_type_witnesses','ordered_sources'):
            plan = deepcopy(self.plan)
            plan[key].pop()
            with self.subTest(table=key),self.assertRaises(ValueError):
                s.check_plan(plan)
        for bad in (self.prior[1:],self.prior[:-2]+self.prior[-2:][::-1],
                    self.prior+[self.units[0]],self.prior[:-3]+self.prior[-2:]):
            with self.assertRaises(ValueError):
                s.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            s.continuation(self.plan,self.units[::-1])

    def test_reject_missing_events(self):
        old,new,plan,events,prior,units = self.args
        for kind in ('FINAL_LOADING','FINAL_HEAD','FINAL_EXPORT','FINAL_DECLARATION','FINAL_WITNESS',
                     'FINAL_COMPLETE','FINAL_END','FINAL_UNITS','HABS_ROW','HABS_END'):
            i = next(i for i,row in enumerate(events) if row[0] == kind)
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                s.audit_records(old,new,plan,events[:i]+events[i+1:],prior,units)
        absent = [row for row in events if row[0] != 'HABS_ROW'
                  or row[3] != f.abbrevs.PACKET.encode().hex()]
        with self.assertRaises(ValueError):
            s.audit_records(old,new,plan,absent,prior,units)

    def test_fresh_type_bijections(self):
        old,new,plan,events,prior,units = self.args
        data = events.copy()
        i = next(i for i,row in enumerate(data) if row[0] == 'FINAL_EXPORT')
        label = data[i][1]
        def pair(a,b):
            left,right = ('var',a),('var',b)
            ty = _type('prod',left,right)
            x,y = ('v','x',left),('v','y',right)
            term = _app(('c',',',_fun(left,right,ty)),x,y)
            return raw(_all([x,y],_eq(ty,term,term)))
        actual = pair('?1','?2')
        data[i:i+1] = [['FINAL_REPARSE',label,pair('?87','?92')],
                       ['FINAL_EXPORT',label,'0','0',actual,actual]]
        result = s.audit_records(old,new,plan,data,prior,units)
        self.assertEqual(result['renamings'][0]['mapping'],{'?87':'?1','?92':'?2'})
        for malformed in (pair('?87','?87'),pair('?2','?99')):
            data[i] = ['FINAL_REPARSE',label,malformed]
            with self.assertRaises(ValueError):
                s.audit_records(old,new,plan,data,prior,units)

    def test_swapped_identical_callback_types(self):
        # Change the parsed equation, exported declaration, free-head parse
        # and kernel specification together. The position check must still
        # distinguish these two fields of identical type.
        old,new,plan,events,prior,units = deepcopy(self.args)
        fields = f.fields()
        self.assertEqual(fields[1],fields[2])
        name = f.PROJECTIONS[1]
        decl = next(d['name'] for d in plan['expected_exact_declaration_bindings'] if d['head'] == name)
        args = f.types._variables(fields)
        ctor = _app(('c',f.CTOR,new['constants'][f.CTOR]),*args)
        ty = new['constants'][name]
        head = ('c',name,ty)
        def wrong(h):
            return _all(args,_eq(fields[1],_app(h,ctor),args[2]))
        index = next(i for i,row in enumerate(events) if row[:2] == ['FINAL_HEAD',decl])
        events[index][-1] = raw(wrong(('v',name,ty)))
        events[index+1][-2:] = [raw(wrong(head))]*2
        code,key = letter_codes(name)
        g,n = ('v','g',_fun(key,ty)),('v','n',key)
        rhs = _app(('c','@',_fun(_fun(g[2],BOOL),g[2])),
                   _bind(None,[g],_all([n],wrong(_app(g,n)))),code)
        record = next(r for r in new['terms']['DEFINITION'] if r['alpha'][1][2][1] == name)
        record['alpha'] = _alpha(_eq(ty,head,rhs))
        with self.assertRaisesRegex(ValueError,'wrong projection '+name):
            s.audit_records(old,new,plan,events,prior,units)


if __name__ == '__main__':
    unittest.main()
