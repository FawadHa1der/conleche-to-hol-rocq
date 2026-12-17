"""Offline source-only checks. No compiler, theorem or dynamic library is loaded."""
from copy import deepcopy
from hashlib import sha256
import json
import re
import unittest
from unittest.mock import patch

import focus_committed as f


class Focus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data,cls.pins,cls.trial = f.prepare()

    def test_scope(self):
        self.assertEqual(sha256(self.data).hexdigest(),self.trial['source_sha256'])
        self.assertEqual(len(self.pins),15)
        self.assertEqual(len(self.trial['abstract_types']),10)
        self.assertEqual(len(self.trial['operations']),7)
        self.assertEqual(len(self.trial['witnesses']),11)
        self.assertNotRegex(self.data,rb'\b(?:new_axiom|mk_thm|new_basic_definition|ASSUME_TAC|Dynlink)\b')
        for key in ('proof_acceptance','full_port_complete','registry_credit','accepted_units'):
            self.assertFalse(self.trial[key])
        for key in ('diagnostic_only','uninterpreted_signature'):
            self.assertTrue(self.trial[key])

    def test_original_and_normalized(self):
        data = self.data
        direct = data.index(b'new_inductive_definition diagnostic_clauses')
        normalized = data.index(b'new_inductive_definition expanded')
        self.assertLess(direct,normalized)
        self.assertEqual(data.count(b'new_inductive_definition'),2)
        self.assertEqual(data.count(b' = prove'),3)
        self.assertEqual(data.count(f.stage.LAND),2)
        self.assertEqual(data.count(b' = new_definition'),1)
        self.assertIn(f.REJECTION.encode(),data[direct:normalized])
        self.assertIn(b'REWR_CONV SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS',data[direct:normalized])
        self.assertIn(b'snapshot != !the_inductive_definitions',data[direct:normalized])
        self.assertIn(b'when tail == prior_relations',data[normalized:])
        self.assertIn(b'let rules = EQ_MP (SYM(SPEC actual equiv)) rr',data[normalized:])
        self.assertIn(b'let cases = CONV_RULE recover cc',data[normalized:])

    def test_inversion(self):
        original = (f.src.ROOT/'hol-light/source_actual_cached_committed_trace.ml').read_bytes()
        staged = f.stage.diagnostic(original)
        self.assertEqual(f.stage.restore(staged),original)
        quotes = re.findall(rb'\x60[^\x60]*\x60',original)
        # Pinned GoodB, its success theorem, original induction quotation
        # twice (unmodified plus normalized), ZERO and SUCCESSOR.
        used = re.findall(rb'\x60[^\x60]*\x60',self.data)
        self.assertEqual(used,[quotes[i] for i in (0,1,3,3,4,5)])
        with self.assertRaises(ValueError):
            f.stage.restore(staged.replace(b'funpow 18',b'funpow 17'))
        with self.assertRaises(ValueError):
            f.stage.diagnostic(original.replace(b'INL err -> T',b'INL err -> F'))

    def test_type_shape(self):
        m = f.model
        original,normalized,bridge,surface = m.model()
        self.assertEqual(m.generated(m.HEAD_TYPE),[])
        self.assertEqual(m.generated(original[0]),['?0'])
        self.assertEqual(m.generated(normalized[0]),[])
        self.assertTrue(all(m.generated(t) == ['?0'] for t in (*original[1],bridge)))
        self.assertTrue(all(not m.generated(t) for t in normalized[1]))
        self.assertEqual(sorted(m.generated(surface[0])),['?0','?1'])
        with self.assertRaises(ValueError):
            m.match_schema(m.good_type(m.ERROR,m.GROUP_VAR),m.good_type(m.ERR_VAR,m.GROUP_VAR))
        with self.assertRaises(ValueError):
            m.match_schema(m.good_type(m.ERR_VAR,m.ERR_VAR),m.good_type(m.ERR_VAR,m.GROUP_VAR))

    def test_good_quantifier_order(self):
        # Synthetic well-typed equality only. The replay still requires
        # the original reparsed quotation and the full observed definition.
        m = f.model
        schema = m.good_type(m.ERR_VAR,m.GROUP_VAR)
        types = {}
        constants = {m.GOOD:schema, '!':m._fun(m._fun(('var','A'),m.BOOL),m.BOOL),
                     '=':m._fun(('var','A'),('var','A'),m.BOOL), '_0':m.NUM}
        state = dict(types=types,constants=constants)

        def atom(s):
            return str(len(s)) + ':' + s

        def encode(t):
            tag = t[0]
            if tag == 'var':
                return 'v' + atom(t[1])
            if tag == 'con':
                types[t[1]] = len(t[2])
                return 't' + atom(t[1]) + '[' + ''.join(map(encode,t[2])) + ']'
            if tag in ('v','c'):
                return tag + atom(t[1]) + encode(t[2])
            return tag + '(' + encode(t[1]) + ')(' + encode(t[2]) + ')'

        x,formal = schema,[]
        for n in ('ds','B','slots','vis','k','result'):
            formal.append(('v',n,x[2][0]))
            x = x[2][1]
        k = formal[4]
        value = m._eq(m.NUM,k,k)
        def equation(order, parameters):
            lhs = m._app(('c',m.GOOD,schema),*parameters)
            return encode(m._all(order,m._eq(m.BOOL,lhs,value))).encode().hex()

        reordered = [formal[i] for i in (0,5,1,2,4,3)]
        original = equation(reordered,formal)
        canonical = m._alpha(m._bind(None,formal,value))
        f.check_good(state,original,original,canonical)
        with self.assertRaises(ValueError):
            f.check_good(state,original,equation(formal,formal),canonical)
        with self.assertRaises(ValueError):
            f.check_good(state,original,original,m._alpha(m._bind(None,reordered,value)))
        altered = equation(reordered,[*formal[:4],('c','_0',m.NUM),formal[5]])
        with self.assertRaises(ValueError):
            f.check_good(state,altered,altered,canonical)

    def test_reject_changed_signature(self):
        with patch.dict(f.model.OPERATIONS,{f.model.WORKER:f.model.BOOL}),self.assertRaises(ValueError):
            f.prepare()
        with patch.object(f,'ATTEMPT',f.ATTEMPT.replace('new_definition:','other:')),self.assertRaises(ValueError):
            f.prepare()

    def test_reject_credit(self):
        for key in f.FLAGS:
            with self.subTest(key=key),self.assertRaisesRegex(ValueError,'scope'):
                altered = deepcopy(self.trial)
                altered[key] = not altered[key]
                f.check_trace([],altered)
        with self.assertRaisesRegex(ValueError,'scope'):
            f.check_trace([],dict(self.trial,registry_credit=False))
        with self.assertRaisesRegex(ValueError,'proof replay'):
            f.check_trace(['COMMITTED_REGISTER'],json.loads(json.dumps(self.trial)))

    def test_truncation(self):
        with self.assertRaisesRegex(ValueError,'incomplete diagnostic'):
            f.check_trace(['FC1393_MODE\tSIGNATURE_ONLY\t0\t0\t0'],self.trial)


if __name__ == '__main__':
    unittest.main()
