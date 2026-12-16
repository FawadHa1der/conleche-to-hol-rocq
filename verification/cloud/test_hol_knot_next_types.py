"""Source and synthetic registration tests. No compiler or HOL process."""
import copy
import hashlib
import json
import unittest

import hol_knot_audit as audit
import hol_knot_sources as sources
import hol_knot_types as types
from hol_stage2_inductives import _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha


def encode(tree):
    """Encode the closed test witnesses in the native term grammar."""
    tag, name, *args = tree
    if tag in ('l', 'a'):
        return f'{tag}({encode(name)})({encode(args[0])})'
    atom = f'{len(name)}:{name}'
    if tag == 'var':
        return 'v' + atom
    if tag == 'con':
        return 't' + atom + '[' + ''.join(map(encode, args[0])) + ']'
    return tag + atom + encode(args[0])


def select(first, last):
    rows = json.loads(sources.PLAN.read_bytes())['ordered_units']
    needed = {u for r in rows[first-1:last] for u in r['dependency_units']}
    prior = {r['unit'] for r in rows[:first-1]}
    return sources.select(first, last, prior | (needed - {r['unit'] for r in rows}))


def fixture(plan):
    """Synthetic decoded delta with bool constants at the two anchor positions."""
    expr, kind = _type('kexpr'), _type('source_split_kind')
    payloads = [expr, BOOL, _nested('prod', kind, _type('constant_val'), expr)]
    var = ('var', 'A')
    quant = _fun(_fun(var, BOOL), BOOL)
    binary = _fun(BOOL, BOOL, BOOL)
    constants = {'!': quant, '?': quant, '/\\': binary, '==>': binary,
                 '=': _fun(var, var, BOOL), 'T': BOOL}
    terms = {'AXIOM': [], 'DEFINITION': [], 'REWRITE': []}
    old = dict(terms=copy.deepcopy(terms), constant_rows=list(constants.items()), type_rows=[])
    arities = {'fun': 2, 'bool': 0, 'kexpr': 0, 'constant_val': 0}
    rows, declarations, witnesses = [], {}, {}
    defs = terms['DEFINITION']

    def define(name, ty, rhs):
        constants[name] = ty
        eq = _eq(ty, ('c', name, ty), rhs)
        defs.insert(0, dict(free_variables=0, alpha=_alpha(eq)))
        return encode(eq).encode().hex()

    anchors = ['source_betaPeelTerm', None, 'source_splitGroupKind']
    plan['expected_exact_declaration_bindings'] = []
    for row, payload, anchor in zip(plan['expected_type_bindings'], payloads, anchors, strict=True):
        name = row['name']
        arities[name] = 0
        rows.insert(0, (name, 0))
        ty, space = _type(name), _type('recspace', payload)
        constants['_mk_' + name] = _fun(space, ty)
        constants['_dest_' + name] = _fun(ty, space)
        cons = [(c['name'], tuple(map(_type, c['fields']))) for c in row['constructors']]
        aliases = []
        for tag, (constructor, fields) in enumerate(cons):
            internal = '_' + str(500 + len(defs))
            schema = _fun(*fields, ty)
            define(internal, schema, types._body(name, tag, fields))
            aliases.append((constructor, schema, ('c', internal, schema)))
        for args in aliases:
            define(*args)
        for key, th in zip(row['witnesses'], types._witnesses(name, cons), strict=True):
            witnesses[key] = encode(th).encode().hex()
        if anchor:
            key = 'Fixture.' + anchor
            plan['expected_exact_declaration_bindings'].append(
                dict(head=anchor, name=key, kind='new_definition'))
            declarations[key] = define(anchor, BOOL, ('c', 'T', BOOL))
    added = list(constants.items())[len(old['constant_rows']):]
    new = dict(terms=terms, constants=constants, types=arities, type_rows=rows,
               constant_rows=added[::-1] + old['constant_rows'])
    return old, new, plan, declarations, witnesses


class NextTypes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(111, 166)
        cls.data = fixture(copy.deepcopy(cls.plan))

    def test_real_source_order_and_counts(self):
        p = self.plan
        links = {c['name']: '_' + str(i + 500) for i, c in enumerate(
            c for r in p['expected_type_bindings'] for c in r['constructors'])}
        names = audit._registration_order(p, links)
        self.assertEqual(len(names), 172)
        self.assertEqual(len(p['expected_exact_declaration_bindings']), 154)
        self.assertEqual(len(p['expected_type_witnesses']), 6)
        self.assertEqual(names[5:12], [
            '_mk_source_cached_whnf_step', '_dest_source_cached_whnf_step',
            '_500', '_501', 'SourceCachedWhnfDone', 'SourceCachedWhnfContinue',
            'source_betaPeelTerm'])
        i = names.index('source_splitGroupKind')
        self.assertEqual(names[i-12:i], [
            '_mk_source_split_kind', '_dest_source_split_kind', '_502', '_503', '_504',
            'SourceSplitDefn', 'SourceSplitThm', 'SourceSplitOpaque',
            '_mk_source_split_group', '_dest_source_split_group', '_505', 'SourceSplitGroup'])

    def test_schema_boundaries_and_prefix(self):
        for start, end, count in [(65, 110, 4), (111, 111, 0), (112, 141, 1),
                                  (142, 142, 2), (143, 166, 0)]:
            p = select(start, end)
            expected = {k: v for k, v in types._schemas().items() if start <= v[0] <= end}
            self.assertEqual(len(expected), count)
            self.assertEqual([r['name'] for r in p['expected_type_bindings']], list(expected))
            for row in p['expected_type_bindings']:
                self.assertEqual(row['quotation_sha256'], expected[row['name']][2])

    def test_decoded_registration_delta(self):
        report = audit.check_delta(*self.data)
        self.assertEqual(len(report['new_types']), 3)
        self.assertEqual(len(report['constructor_links']), 6)
        self.assertEqual(len(report['bijections']), 6)
        self.assertEqual(report['new_definitions'], 14)  # 12 primitive + 2 anchors
        self.assertEqual(report['new_constants'], 20)
        self.assertFalse(report['full_port_complete'])

    def test_reject_modified_source_or_fields(self):
        *_, p, decls, witnesses = data = copy.deepcopy(self.data)
        row = p['expected_type_bindings'][2]
        row['constructors'][0]['fields'].reverse()
        with self.assertRaisesRegex(ValueError, 'constructor fields'):
            audit.check_delta(*data)
        row['quotation'] = row['quotation'].replace('constant_val', 'kexpr')
        row['quotation_sha256'] = hashlib.sha256(row['quotation'].encode()).hexdigest()
        with self.assertRaisesRegex(ValueError, 'changed type declaration'):
            audit.check_delta(*data)

    def test_reject_wrong_primitive_and_bijection(self):
        data = copy.deepcopy(self.data)
        new = data[1]
        definitions = new['terms']['DEFINITION']
        # Substitute a different tag with the same kexpr field type.
        by_head = {r['alpha'][1][2][1]: r for r in definitions}
        row, other = by_head['_500'], by_head['_501']
        before = row['alpha']
        row['alpha'] = (*before[:2], other['alpha'][2])
        with self.assertRaisesRegex(ValueError, 'primitive constructor body'):
            audit.check_delta(*data)
        row['alpha'] = before
        new['constants']['_mk_source_split_kind'] = _fun(_type('recspace', _type('kexpr')),
                                                         _type('source_split_kind'))
        with self.assertRaisesRegex(ValueError, 'abstraction or representation'):
            audit.check_delta(*data)

    def test_reject_reordered_constants_or_types(self):
        for field in ('type_rows', 'constant_rows'):
            data = copy.deepcopy(self.data)
            rows = data[1][field]
            rows[0], rows[1] = rows[1], rows[0]
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, 'extension'):
                audit.check_delta(*data)

    def test_reject_swapped_or_missing_witness(self):
        data = copy.deepcopy(self.data)
        witnesses = data[-1]
        first, second = list(witnesses)[:2]
        witnesses[first] = witnesses[second]
        with self.assertRaisesRegex(ValueError, 'unexpected datatype theorem'):
            audit.check_delta(*data)
        del witnesses[first]
        with self.assertRaisesRegex(ValueError, 'witness sequence'):
            audit.check_delta(*data)


if __name__ == '__main__':
    unittest.main()
