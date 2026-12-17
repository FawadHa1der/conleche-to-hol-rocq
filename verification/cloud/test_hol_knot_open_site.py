"""Synthetic typed events only. No HOL execution and no proof credit."""
import copy
import hashlib
import unittest

import hol_knot_open_site as observer
from hol_stage2_inductives import _all, _app, _eq, _fun, _join, _type
from hol_stage2_linux_audit_v1 import BOOL, _term
from test_hol_knot_next_types import encode, select


def fixture(renamed=True):
    kind, site, error, state = map(_type, ('source_error_kind','source_error_site',
                                        'source_error','source_cached_state'))
    a, b = ('var','?512'), ('var','?404')
    if not renamed:
        a = b
    name, head = observer.NAME, observer.HEAD
    def cached(t):
        return _fun(state,_type('sum',error,_type('prod',t,state)))
    opt = lambda t: _type('option',t)
    scheme = lambda t: _fun(site,opt(t),cached(t))
    constants = {'=':_fun(a,a,BOOL), '!':_fun(_fun(a,BOOL),BOOL), '/\\':_fun(BOOL,BOOL,BOOL),
                 'SourceExhausted':kind, 'MK_source_error':_fun(kind,site,error),
                 'source_cachedThrow':_fun(error,cached(a)), 'source_cachedPure':_fun(a,cached(a)),
                 'NONE':opt(a), 'SOME':_fun(a,opt(a)), head:scheme(b)}
    registry = {'types':{'fun':2,'bool':0,'source_error_kind':0,'source_error_site':0,
                         'source_error':0,'source_cached_state':0,'option':1,'prod':2,'sum':2},
                'constants':constants}
    def term(parameter, public, close, site_name='site'):
        x = ('v',site_name,site)
        y = ('v','elem',parameter)
        tm = _app(('c' if public else 'v',head,scheme(parameter)),x)
        raised = _app(('c','source_cachedThrow',_fun(error,cached(parameter))),
                      _app(('c','MK_source_error',constants['MK_source_error']),
                           ('c','SourceExhausted',kind),x))
        normal = _app(('c','source_cachedPure',_fun(parameter,cached(parameter))),y)
        left = _eq(cached(parameter),_app(tm,('c','NONE',opt(parameter))),raised)
        right = _all([y],_eq(cached(parameter),
                             _app(tm,_app(('c','SOME',_fun(parameter,opt(parameter))),y)),normal))
        if close:
            left,right = _all([x],left),_all([x],right)
        return encode(_join('/\\',left,right)).encode().hex()
    rows = [['NEXT_OPEN_SITE',name,'0','1',term(a,False,False),term(b,True,False)],
            ['NEXT_HEAD',name,head,term(a,False,True)],
            ['NEXT_RENAME',name,a[1],b[1],term(a,True,True)],
            ['NEXT_DECLARATION',name,'0','0',term(b,True,True),term(b,True,True,'z')]]
    return registry, rows if renamed else rows[:2] + rows[3:]


class OpenSite(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(115,115)

    def test_observer_only(self):
        plan = copy.deepcopy(self.plan)
        text = observer.render(plan).decode()
        self.assertEqual(plan,self.plan)
        self.assertEqual(text.count('NEXT_OPEN_SITE'),1)
        self.assertIn('let closed = end_itlist CONJ (map (GEN site) (CONJUNCTS th))',text)
        old = select(111,114)
        self.assertEqual(observer.render(old),observer.knot.render(old,'NEXT_'))
        self.assertEqual(observer.verify([],{},old),([],None))
        target, = [e for e in plan['expected_exact_declaration_bindings'] if e['name']==observer.NAME]
        target['quotation'] += ' '
        target['quotation_sha256'] = hashlib.sha256(target['quotation'].encode()).hexdigest()
        with self.assertRaises(ValueError):
            observer.render(plan)

    def test_clausewise_generalization(self):
        state,rows = fixture()
        cleaned,extra = observer.verify(rows,state,self.plan)
        self.assertEqual(cleaned,rows[1:])
        self.assertEqual(extra['public'],rows[0][5])
        def decode(raw,free):
            return _term(raw,state['types'],state['constants'],free)['alpha']
        expr = observer.knot.rename(decode(cleaned[0][3],1),'?512','?404')
        self.assertEqual(observer.knot.recursive_body(expr,observer.HEAD,state['constants'][observer.HEAD]),
                         decode(cleaned[-1][5],0))

    def test_matching_polymorphic_schemes(self):
        state, rows = fixture(renamed=False)
        cleaned, extra = observer.verify(rows, state, self.plan)
        self.assertEqual(cleaned, rows[1:])
        self.assertEqual(extra['opened'], rows[0][4])
        self.assertEqual(cleaned[1][0], 'NEXT_DECLARATION')
        self.assertEqual(observer.knot.recursive_body(
            _term(cleaned[0][3], state['types'], state['constants'], 1)['alpha'],
            observer.HEAD, state['constants'][observer.HEAD]),
            _term(cleaned[1][5], state['types'], state['constants'], 0)['alpha'])

    def test_extra_protocol_records_fail_before_delta(self):
        state, rows = fixture()
        plan = dict(self.plan, expected_exact_exports=[], expected_type_witnesses=[],
                    expected_exact_declaration_bindings=[
                        r for r in self.plan['expected_exact_declaration_bindings']
                        if r['name'] == observer.NAME])
        cleaned, _ = observer.verify(rows, state, plan)
        # Additional HEAD or DECLARATION records survive preprocessing and
        # must fail in audit_records before it considers primitive registration.
        for extra in (cleaned[:1], cleaned[-1:]):
            for altered in (extra + cleaned, cleaned + extra):
                with self.subTest(event=extra[0][0]), self.assertRaisesRegex(
                        ValueError, 'unexpected audit record'):
                    observer.knot.audit_records({}, state, plan,
                        [['NEXT_LOADING','Audit'], *altered, ['NEXT_COMPLETE']],
                        [], ['Audit','End'], 'Audit', 'End', 'NEXT_')

    def test_missing_extra_or_invalid_raw_evidence(self):
        state,rows = fixture()
        bad = [rows[1:],rows[:1]+rows,rows[:-1],rows[:-2]+rows[-1:],list(reversed(rows))]
        for index,field,value in [(0,1,'other'),(0,2,'1'),(0,3,'0'),(0,4,rows[0][5]),
                                  (0,5,rows[1][3]),(1,3,rows[0][4]),(2,3,'?999'),(2,4,rows[3][5]),
                                  (3,5,rows[0][5]),(3,4,rows[2][4]),
                                  (0,5,rows[0][5].replace(b'v4:site'.hex(),b'v4:spot'.hex()))]:
            changed = copy.deepcopy(rows)
            changed[index][field] = value
            bad.append(changed)
        for altered in bad:
            with self.assertRaises(ValueError):
                observer.verify(altered,state,self.plan)
        state['constants'][observer.HEAD] = observer.formulas(BOOL)[0]
        with self.assertRaises(ValueError):
            observer.verify(rows,state,self.plan)


if __name__ == '__main__':
    unittest.main()

