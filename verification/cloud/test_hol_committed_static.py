"""Finite source and syntax checks. No HOL evaluation or proof acceptance."""
from copy import deepcopy
import re
import unittest

import hol_knot_committed_segment as s
from hol_knot_abbrevs import (PIN, PIN_TYPE, PRIOR, FIELDS, EXPR, NAME, PROOFS,
                               TYPES, constructor_scheme)
from hol_knot_scan_types import witnesses, body, layout
from hol_stage2_inductives import _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha

m, r = s.model, s.reg


def atom(name):
    return str(len(name)) + ':' + name


def encode_type(ty, types):
    if ty[0] == 'var':
        return 'v' + atom(ty[1])
    assert ty[0] == 'con'
    assert types.setdefault(ty[1], len(ty[2])) == len(ty[2])
    return 't' + atom(ty[1]) + '[' + ''.join(encode_type(t,types) for t in ty[2]) + ']'


def encode_term(tm, state):
    def encode(t):
        tag, x, y = t
        if tag in ('v','c'):
            if tag == 'c':
                state['constants'].setdefault(x,y)
            return tag + atom(x) + encode_type(y,state['types'])
        return tag + '(' + encode(x) + ')(' + encode(y) + ')'
    return encode(tm).encode().hex()


def symbolic_state():
    a, b = ('var','A'), ('var','B')
    return dict(types={}, constants={
        '!': _fun(_fun(a,BOOL),BOOL), '?': _fun(_fun(a,BOOL),BOOL),
        '=': _fun(a,a,BOOL), ',': _fun(a,b,_type('prod',a,b)),
        'INR': _fun(b,_type('sum',a,b)),
        'EL': _fun(m.NUM,_type('list',a),a), 'LENGTH': _fun(_type('list',a),m.NUM),
        m.GOOD: m.good_type(m.ERR_VAR,m.GROUP_VAR)})


def packet_state():
    constants = {'source_mkNatPinSet':constructor_scheme([('var','?'+str(i)) for i in range(25)])}
    constants.update({key:_fun(PIN_TYPE,field) for key,field in FIELDS.items()})
    for suffix, field in [('DeclPin',EXPR),('CertProofs',PROOFS),('TypePins',TYPES)]:
        constants['source_divMod' + suffix] = _fun(PIN_TYPE,NAME,field)
    return dict(constants=constants,types={})


def packet_fixture(units, begin):
    old, new = packet_state(), packet_state()
    rows = []
    table = {**PRIOR, PIN:PIN_TYPE}
    for unit in ['BEFORE',*units]:
        state = old if unit == 'BEFORE' else new
        if unit == begin:
            table[r.PACKET] = r.PACKET_TYPE
        if unit != 'BEFORE':
            rows.append([s.TAG+'LOADING',unit])
        for i,(key,val) in enumerate(sorted(table.items())):
            rows.append(['HABS_ROW',unit,str(i),key.encode().hex(),
                         encode_type(val,state['types']).encode().hex()])
        rows.append(['HABS_END',unit,str(len(table))])
        if unit != 'BEFORE':
            rows.append([s.TAG+'UNITS',unit])
    return old,new,rows


class Static(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rows = s.semantic.root({})['ordered_units']
        names = {r['unit'] for r in rows}
        needed = {u for row in rows[s.FIRST-1:s.LAST] for u in row['dependency_units']}
        prior = [rows[i-1]['unit'] for i in s.semantic.schedule(1,s.FIRST-1)] + sorted(needed - names)
        cls.prior = prior + [s.knot.ARITH_UNIT,s.irun.ARITH,s.previous.ARITH,s.previous.AUDITOR,s.previous.TERMINAL]
        cls.plain,cls.diag = [s.extension(cls.prior,{},normalized=x) for x in (False,True)]

    def test_plans(self):
        p,f,u,o = self.plain
        q,g,v,a = self.diag
        self.assertEqual((u,o),(v,a))
        self.assertEqual(s.continuation(p,u),s.continuation(q,v))
        self.assertEqual([name for name in f if f[name] != g[name]],
                         [r.UNIT.lower()+'.ml',s.AUDITOR.lower()+'.ml'])
        self.assertEqual([key for key in p if p[key] != q[key]],['committed_normalization','staged_trace_sha256'])
        wrong = deepcopy(p)
        wrong['committed_normalization'] = True
        with self.assertRaises(ValueError):
            s.check_plan(wrong)
        for plan in (p,q):
            with self.assertRaises(ValueError):
                s.registry(self.prior,plan,u[::-1])

    def test_inversion(self):
        name = r.UNIT.lower() + '.ml'
        plain,diag = self.plain[1][name],self.diag[1][name]
        original = s.tactics.restore(1393,plain)
        self.assertEqual(s.norm.restore(diag),original)
        self.assertEqual(plain.count(s.tactics.LAND),2)
        self.assertNotIn(b'REWRITE_TAC[source_actual_cached_committed_cases;',plain)
        for data in (plain,diag):
            self.assertEqual(re.findall(rb'\x60[^\x60]*\x60',original),re.findall(rb'\x60[^\x60]*\x60',data))
        for changed in (diag.replace(b'funpow 6',b'funpow 5'),diag.replace(b'EL k vis',b'EL i vis'),plain):
            with self.assertRaises(ValueError):
                s.norm.restore(changed)
        with self.assertRaises(ValueError):
            s.tactics.restore(1393,diag)

    def test_term_model(self):
        orig,norm,eq,observations = m.model()
        self.assertEqual(m.generated(orig[0]),['?0'])
        self.assertEqual(m.generated(norm[0]),[])
        self.assertEqual(m.generated(m.HEAD_TYPE),[])
        state = symbolic_state()
        encode = lambda t:encode_term(t,state)
        raw,registered = [list(map(encode,triple)) for _,triple in (orig,norm)]
        eq_raw = encode(eq)
        surface = list(map(encode,observations))
        m.check_bridge(state,raw,eq_raw)
        m.check_registered(state,{m.HEAD:_alpha(norm[0])},registered,normalized=True)
        m.check_surface(state,surface)
        for wrong in (raw[::-1],registered,raw[:2]):
            with self.assertRaises(ValueError):
                m.check_bridge(state,wrong,eq_raw)
        with self.assertRaises(ValueError):
            m.check_registered(state,{m.HEAD:_alpha(orig[0])},registered,normalized=True)
        with self.assertRaises(ValueError):
            m.match_schema(m.good_type(m.ERROR,m.GROUP_VAR),m.good_type(m.ERR_VAR,m.GROUP_VAR))
        with self.assertRaises(ValueError):
            m.match_schema(m.good_type(m.ERR_VAR,m.ERR_VAR),m.good_type(m.ERR_VAR,m.GROUP_VAR))
        m.match_schema(m.good_type(('var','?77'),('var','?88')),m.good_type(m.ERR_VAR,m.GROUP_VAR))

    def test_packet_snapshots(self):
        units = self.plain[2]
        def check(old,new,rows):
            return r.types.abbreviations(old,new,units,rows,s.TAG,packet_unit=r.OWNER)

        old,new,rows = packet_fixture(units,r.OWNER)
        retained,summary = check(old,new,rows)
        self.assertEqual(len(retained),2*len(units))
        self.assertEqual(summary['snapshots'],15)
        self.assertEqual(summary['added'],['source_pub_packet'])
        for start in (None,units[0],units[2],units[-1]):
            with self.assertRaises(ValueError):
                check(*packet_fixture(units,start))
        damaged = deepcopy(rows)
        packet = next(row for row in damaged if row[0] == 'HABS_ROW' and row[3] == r.PACKET.encode().hex())
        packet[4] = encode_type(m.NUM,new['types']).encode().hex()
        with self.assertRaises(ValueError):
            check(old,new,damaged)
        with self.assertRaises(ValueError):
            check(old,new,rows[:-1])

    def test_publication_shapes(self):
        plan = self.plain[0]
        for row in plan['expected_type_bindings']:
            name = row['name']
            _,digest,clauses = r.SPECS[name]
            ty, slots = _type(name),layout(clauses)
            state, rhs, proofs = symbolic_state(),{},{}
            schema = _type('recspace',m._nested('prod',*slots))
            state['constants'].update({'_mk_'+name:_fun(schema,ty),'_dest_'+name:_fun(ty,schema)})
            for i,(con,fields) in enumerate(clauses):
                alias = '_' + str(i)
                state['constants'][con] = state['constants'][alias] = _fun(*fields,ty)
                rhs[con] = ('c',alias,_fun(*fields,ty))
                rhs[alias] = _alpha(body(ty,slots,i,fields))
            for key,term in zip(row['witnesses'],witnesses(ty,clauses),strict=True):
                proofs[key] = encode_term(term,state)
            _,defined,links = r.types.simple(row,clauses,digest,state,rhs,proofs)
            self.assertEqual(len(defined),2*len(clauses))
            self.assertEqual(len(links),len(clauses))
            with self.assertRaises(ValueError):
                r.types.simple(row,clauses,digest,state,dict(rhs,_0=()),proofs)


if __name__ == '__main__':
    unittest.main()
