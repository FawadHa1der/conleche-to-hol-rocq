"""Synthetic decoder tests for Scan.scan_value. No HOL process or compiler."""
import copy
import hashlib
import unittest
from pathlib import Path

import hol_knot_scan_value as s
import hol_knot_types
from hol_stage2_inductives import _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _term
from test_hol_knot_next_types import encode


def raw(tree):
    return encode(tree).encode().hex()


def fixture(index=12001):
    # Pass every generated term through the standard HOL encoding and type
    # checker, including the otherwise unobserved nested helper definitions.
    a, b = ('var', 'A'), ('var', 'B')
    quantifier, seq = _fun(_fun(a, BOOL), BOOL), _fun(s.NUM, a)
    space = _type('recspace', a)
    constants = {'!': quantifier, '?': quantifier, '@': _fun(_fun(a, BOOL), a),
                 '/\\': _fun(BOOL, BOOL, BOOL), '==>': _fun(BOOL, BOOL, BOOL),
                 '=': _fun(a, a, BOOL), 'T': BOOL, ',': _fun(a, b, _type('prod', a, b)),
                 'NIL': _type('list', a), 'CONS': _fun(a, _type('list', a), _type('list', a)),
                 'NUMERAL': _fun(s.NUM, s.NUM), 'SUC': _fun(s.NUM, s.NUM), '_0': s.NUM,
                 'FCONS': _fun(a, seq, seq), 'BOTTOM': space,
                 'CONSTR': _fun(s.NUM, a, _fun(s.NUM, space), space)}
    types = dict(bool=0, num=0, fun=2, prod=2, list=1, recspace=1)
    terms = dict(AXIOM=[], REWRITE=[], DEFINITION=[])
    old = dict(types=types, constants=constants, terms=terms, type_rows=list(types.items()),
               constant_rows=list(constants.items()))
    new = copy.deepcopy(old)
    helpers = [f'list_{index}', f'prod_{index+1}', f'list_{index+2}']
    for name in sorted(helpers) + ['scan_value']:
        new['types'][name] = 0
        new['type_rows'].insert(0, (name, 0))
    generated = [f'_{index+n}' for n in (*range(3, 14), 55, 107, 195)]
    additions, rhs = s._model(list(map(_type, helpers)), generated)
    for name, ty in additions.items():
        new['constants'][name] = ty
        if name in rhs:
            eq = _eq(ty, ('c', name, ty), rhs[name])
            row = _term(raw(eq), new['types'], new['constants'], 0)
            new['terms']['DEFINITION'].insert(0, row)
        new['constant_rows'].insert(0, (name, ty))
    public = dict(zip(helpers, (s.FIELDS, s.FIELD, s.VALUES), strict=True))
    order = [public[h] for h in sorted(helpers)] + [s.VALUE]
    proofs = dict(zip(s.WITNESSES, map(raw, s._witnesses(order)), strict=True))
    return old, new, proofs


class ScanValue(unittest.TestCase):
    def test_source(self):
        text = (Path(hol_knot_types.__file__).resolve().parents[2] / 'hol-light/scan.ml').read_bytes()
        self.assertEqual(hashlib.sha256(text).hexdigest(),
                         'c3b288bb5482a921627eac5c355f214b4ec1fea144a3c595d2c9c8810253df78')
        quote = text.split(b'let scan_value_INDUCT, scan_value_RECURSION = define_type')[1].split(b'"')[1]
        self.assertEqual(b' '.join(quote.split()), b'scan_value = ScanNat num | ScanStr (num list) | '
                         b'ScanBool bool | ScanList (scan_value list) | ScanObject ((num # scan_value) list) | ScanUnit')

    def test_generated_names(self):
        for index in (10001, 9999):
            types, constants, bodies = s.verify_scan_value(*fixture(index))
            self.assertEqual((len(types), len(constants), len(bodies)), (4, 28, 20))
            self.assertEqual(types[-1], 'scan_value')
            self.assertEqual(constants[8:], bodies)
            self.assertEqual(bodies[-6:], ['ScanNat', 'ScanStr', 'ScanBool',
                                           'ScanList', 'ScanObject', 'ScanUnit'])

    def test_bad_primitive(self):
        old, new, proofs = fixture()
        for row in new['terms']['DEFINITION']:
            # Every single primitive body must be accounted for.
            tree = row['alpha']
            row['alpha'] = ('a', tree[1], tree[1][2])
            with self.assertRaisesRegex(ValueError, 'constructor body'):
                s.verify_scan_value(old, new, proofs)
            row['alpha'] = tree

    def test_changed_conversions(self):
        # Transport via choice is required for every list or pair. Replacing
        # its defining predicate with T is well-typed and still rejected.
        old, new, proofs = fixture()
        for row in new['terms']['DEFINITION'][6:9]:
            tree = row['alpha']

            def drop_choice(node):
                if node[0] == 'a' and node[1][:2] == ('c', '@'):
                    return ('a', node[1], ('l', node[2][1], ('c', 'T', BOOL)))
                if node[0] == 'a':
                    return ('a', drop_choice(node[1]), drop_choice(node[2]))
                if node[0] == 'l':
                    return ('l', node[1], drop_choice(node[2]))
                return node

            row['alpha'] = drop_choice(tree)
            with self.assertRaisesRegex(ValueError, 'constructor body'):
                s.verify_scan_value(old, new, proofs)
            row['alpha'] = tree

    def test_bad_witness(self):
        old, new, proofs = fixture()
        # Keep the theorem's type and all its binders, except interpret every
        # contribution of ScanNat n as ScanNat (SUC n).
        def altered(node):
            if node[0] == 'a' and node[1][:2] == ('c', 'ScanNat'):
                return _app(node[1], _app(('c', 'SUC', _fun(s.NUM, s.NUM)), node[2]))
            if node[0] in ('a', 'l'):
                return (node[0], altered(node[1]), altered(node[2]))
            return node

        witnesses = s._witnesses([s.FIELDS, s.VALUES, s.FIELD, s.VALUE])
        for key, tree in zip(s.WITNESSES, witnesses, strict=True):
            changed = raw(altered(tree))
            self.assertNotEqual(changed, proofs[key])
            with self.assertRaisesRegex(ValueError, 'nested witness'):
                s.verify_scan_value(old, new, {**proofs, key: changed})

    def test_bad_registry(self):
        for key in ('type_rows', 'constant_rows', 'DEFINITION'):
            old, new, proofs = fixture()
            rows = new['terms'][key] if key == 'DEFINITION' else new[key]
            rows[1], rows[2] = rows[2], rows[1]
            with self.assertRaises(ValueError):
                s.verify_scan_value(old, new, proofs)

    def test_bad_inheritance(self):
        old, new, proofs = fixture()
        new['constant_rows'][-1] = new['constant_rows'][-2]
        with self.assertRaisesRegex(ValueError, 'changed prior'):
            s.verify_scan_value(old, new, proofs)


if __name__ == '__main__':
    unittest.main()
