"""Source checks and isolated adversarial fixtures only. No HOL execution."""
from collections import Counter
import copy
import hashlib
import itertools
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import hol_knot_lfp_segment as segment
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, Decoder, _alpha
from test_hol_knot_abbrevs import records, state
from test_hol_knot_nat_ops import fixture
from test_hol_knot_next_types import encode


def prior():
    rows = json.loads(segment.pins.sources.PLAN.read_bytes())['ordered_units']
    required = {name for row in rows[355:567] for name in row['dependency_units']}
    prefix = {r['unit'] for r in rows[:355]} | (required - {r['unit'] for r in rows})
    return sorted(prefix) + [segment.nat.AUDITOR, segment.nat.TERMINAL]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def raw(tree):
    return encode(tree).encode().hex()


def operations():
    """Re-encode the two equations using the reviewed type names, no logs."""
    rows, registry = fixture()
    names = ((700445, 700444, 700433, 700446), (700460, 700459, 700453))
    targets = ((647139, 647138, 647131, 647140), (647142, 647150, 647153))
    for i, (src, dst) in enumerate(zip(names, targets, strict=True), 1):
        label = 'source_natOp' + str(i)
        for values, row, offset in ((src, rows[2*i-2], 10*i), (dst, rows[2*i-1], 50+10*i)):
            tree = Decoder(bytes.fromhex(row[-1]), registry['types'], registry['constants']).term()[2]
            mapping = {('var', '?' + str(offset+j)): ('var', '?' + str(x))
                       for j, x in enumerate(values)}
            value = raw(segment.nat.ops.multi.substitute(tree, mapping))
            if values == src:
                row[2] = value
            else:
                row[4:] = [value, value]
                registry['constants'][label] = segment.nat.ops.multi.substitute(
                    registry['constants'][label], mapping)
    return rows, registry


class Source(unittest.TestCase):
    def test_full_preparation(self):
        inputs = {}
        plan, files, units, opens = segment.extension(prior(), inputs)
        self.assertEqual((plan['first'], plan['last']), (356, 567))
        self.assertEqual((len(files), len(units), len(opens)), (214, 214, 212))
        self.assertEqual(len(plan['expected_exact_exports']), 810)
        decls = plan['expected_exact_declaration_bindings']
        self.assertEqual(Counter(row['kind'] for row in decls),
                         {'new_definition': 78, 'new_recursive_definition': 29})
        self.assertFalse(plan['proof_acceptance'] or plan['full_port_complete'])
        self.assertEqual(6 + sum((len(list(g))+15)//16 for _, g in itertools.groupby(opens.values())), 194)
        for path, pin in segment.CHECKERS.items():
            self.assertEqual(inputs[str(path)], pin)
        for module in (segment, segment.nat.ops, segment.nat.ops.multi, segment.pins.render):
            p = Path(module.__file__).resolve()
            self.assertEqual(inputs[str(p)], digest(p.read_bytes()))
        for row in plan['ordered_sources']:
            src = row['source']
            key = str(segment.pins.sources.local(src['path']))
            self.assertEqual(inputs[key], src['sha256'])
            self.assertEqual(digest(files[row['unit'].lower()+'.ml']), src['historical_sha256'])
        observer = files[segment.AUDITOR.lower()+'.ml']
        control = segment.continuation(units)
        self.assertEqual(digest((json.dumps(plan, indent=2, sort_keys=True)+'\n').encode()),
                         '5cde7f090dc1c451189acb09685ade7948f5883486d3fe70f4b392af78f66694')
        self.assertEqual(digest(observer),
                         '68de4b3eb1dd12431c3d4883d38ebe02ba2595ac670921861df03064f7cf42b2')
        self.assertEqual(digest(control),
                         'c1f7c32cf880d27616745e334404efebfce7495d1eae9790b86f6cd3e816b336')
        self.assertEqual(files[segment.TERMINAL.lower()+'.ml'], b'let () = print_endline "LFP_END"\n')
        for marker in (b'LFP_BEGIN', b'LFP_UNITS', b'HABS_ROW', b'check_state ()', b'emit_state "LFP"'):
            self.assertIn(marker, control)
        for marker in (b'LFP_HEAD', b'LFP_RENAME', b'LFP_WITNESS', b'if hyp th <> []', b'frees actual <> []'):
            self.assertIn(marker, observer)
        for row in plan['expected_exact_exports'] + decls:
            self.assertIn(json.dumps(row['quotation']).encode(), observer)
        for name in segment.WITNESSES:
            self.assertIn(f'("{name}", {name})'.encode(), observer)
        names = segment.pins.hol_knot_audit._registration_order(plan, {'SourceLfpDatum': '_700000'})
        self.assertEqual(len(names), 111)
        i = names.index('source_lfpNames')
        self.assertEqual(names[i-4:i], ['_mk_source_lfp_datum', '_dest_source_lfp_datum',
                                       '_700000', 'SourceLfpDatum'])

    def test_type_boundary_and_slices(self):
        earlier = prior()
        for last, counts in ((356, (6, 1, 0)), (533, (652, 54, 0)), (534, (655, 76, 2))):
            plan, files, units, opens = segment.extension(earlier, {}, last)
            self.assertEqual(tuple(len(plan[k]) for k in ('expected_exact_exports',
                'expected_exact_declaration_bindings', 'expected_type_witnesses')), counts)
            self.assertEqual(len(files), len(units))
            self.assertEqual(len(opens), last - 355)
        for key, value in (('expected_type_bindings', []), ('expected_type_witnesses', []),
                           ('expected_type_witnesses', segment.WITNESSES[::-1])):
            with self.assertRaises(ValueError):
                segment.render({**plan, key: value})
        plan['expected_type_bindings'][0]['quotation'] += ' '
        with self.assertRaisesRegex(ValueError, 'datatype'):
            segment.render(plan)

    def test_reject_aliases_stale_pins_and_ranges(self):
        earlier = prior()
        for last in (355, 568, True, 356.0):
            with self.assertRaises(ValueError):
                segment.extension(earlier, {}, last)
        for invalid in (earlier[:-1], earlier[::-1], [segment.FIRST_UNIT.lower()] + earlier):
            with self.assertRaises(ValueError):
                segment.extension(invalid, {}, 356)
        for path in segment.CHECKERS:
            with self.assertRaises(ValueError):
                segment.extension(earlier, {str(path): '0'*64}, 356)
        with self.assertRaises(ValueError):
            segment.continuation([segment.FIRST_UNIT, segment.TERMINAL])


class Inheritance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.operations, cls.registry = operations()
        cls.before = ('KNOT_COMPLETE\nNEXT_BEGIN\nHSET_END\nNEXT_END\nPINS_BEGIN\nHABS_END\tBEFORE\t2\n'
                      'PINS_END\nPOST_BEGIN\nPOST_END\nNAT_BEGIN\nNAT_RENAME\tx\n' +
                      ''.join('\t'.join(row)+'\n' for row in cls.operations) +
                      'NAT_END\nCLOUD_STAGE2_STATE_END\tNAT\t0\t0\t0\t0\t0\n')
        cls.after = (cls.before + 'LFP_BEGIN\nHABS_END\tBEFORE\t3\nLFP_LOADING\tB\nLFP_UNITS\tB\tA\tB\n'
                     'CLOUD_STAGE2_STATE_END\tLFP\t0\t0\t0\t0\t0\n')

    def test_equations_and_maps(self):
        segment._operations(self.operations, self.registry)
        with self.assertRaisesRegex(ValueError, 'type maps'):
            segment._operations(*fixture())
        for index in (1, 2):
            with self.assertRaisesRegex(ValueError, 'body'):
                segment._operations(*fixture(error=index))
        for invalid in (self.operations[:-2], self.operations[2:]+self.operations[:2]):
            with self.assertRaises(ValueError):
                segment._operations(invalid, self.registry)

    def test_lockstep(self):
        actual = self.after.replace('PINS_END', 'Tactic timings may differ\nPINS_END')
        with patch.object(segment.knot, 'final_state', side_effect=[self.registry, {}]) as decode:
            old, new, rows = segment.records(self.before, actual)
        self.assertEqual([call.args[1] for call in decode.call_args_list], ['NAT', 'LFP'])
        self.assertEqual((old, new), (self.registry, {}))
        self.assertEqual(rows, [['HABS_END', 'BEFORE', '3'], ['LFP_LOADING', 'B'], ['LFP_UNITS', 'B', 'A', 'B']])

    def test_tampering_and_truncation(self):
        with patch.object(segment.knot, 'final_state', return_value=self.registry):
            for left, right in (('NEXT_END', 'NEXT_BAD'), ('HABS_END', 'HABS_BAD'), ('PINS_END', 'PINS_BAD'),
                    ('POST_BEGIN', 'POST_CHANGED'), ('NAT_MULTI_PARSE', 'NAT_BAD'), ('NAT_RENAME', 'NAT_BAD'),
                    ('LFP_BEGIN', 'LFP_BEGIN\nLFP_BEGIN'), ('LFP_BEGIN', ''), ('LFP_BEGIN', 'noise\nLFP_BEGIN'),
                    ('LFP_LOADING', 'Fatal error: x'), ('LFP_LOADING', 'Exception: x'),
                    ('LFP_LOADING', 'LFP_LOADING\x00'), ('LFP_LOADING', 'LFP_LOADING\v')):
                with self.subTest(change=right), self.assertRaises(ValueError):
                    segment.records(self.before, self.after.replace(left, right))
            for bad in (self.after[:-1], self.after+'extra\n', self.after+'LFP_END\n'):
                with self.assertRaises(ValueError):
                    segment.records(self.before, bad)


def letter_codes(name):
    """The choice argument encodes every character of the recursive head."""
    num = _type('num')
    def numeral(ch):
        bits = ('c', '_0', num)
        for bit in bin(ord(ch))[2:]:
            bits = _app(('c', 'BIT' + bit, _fun(num, num)), bits)
        return _app(('c', 'NUMERAL', _fun(num, num)), bits)
    value, ty = numeral(name[-1]), num
    for ch in reversed(name[:-1]):
        pair = _type('prod', num, ty)
        value = _app(('c', ',', _fun(num, ty, pair)), numeral(ch), value)
        ty = pair
    return value, ty


def typed_fixture():
    """Synthetic reduced delta retaining the actual first projection of row 534."""
    plan, _, units, _ = segment.extension(prior(), {}, 534)
    previous = [segment.nat.AUDITOR, segment.nat.TERMINAL]
    datum, num = _type(segment.DATUM), _type('num')
    types = segment.pins.hol_knot_types
    _, _, _, constructors = types._schemas()[segment.DATUM]
    (constructor, fields), = constructors
    data = [('v', 'x'+str(i), field) for i, field in enumerate(fields)]
    old = state()
    del old['types'][segment.DATUM]
    old['types']['recspace'] = 1
    old['constants']['?'] = old['constants']['!']
    old['constants']['==>'] = _fun(BOOL, BOOL, BOOL)
    old['constants']['LENGTH'] = _fun(_type('list', ('var', 'A')), num)
    old.update(terms={'AXIOM': [], 'DEFINITION': [], 'REWRITE': []},
               constant_rows=list(old['constants'].items()), type_rows=list(old['types'].items()))
    new = copy.deepcopy(old)
    new['types'][segment.DATUM] = 0
    new['type_rows'].insert(0, (segment.DATUM, 0))

    def add(name, ty, body=None):
        new['constants'][name] = ty
        new['constant_rows'].insert(0, (name, ty))
        if body is not None:
            alpha = _alpha(_eq(ty, ('c', name, ty), body))
            new['terms']['DEFINITION'].insert(0, dict(free_variables=0, alpha=alpha))

    space = _type('recspace', _nested('prod', *fields))
    add('_mk_' + segment.DATUM, _fun(space, datum))
    add('_dest_' + segment.DATUM, _fun(datum, space))
    schema = _fun(*fields, datum)
    add('_700000', schema, types._body(segment.DATUM, 0, fields))
    add(constructor, schema, ('c', '_700000', schema))
    head = 'source_lfpNames'
    ty = _fun(datum, fields[0])
    projection = ('c', head, ty)
    def clause(fn):
        argument = _app(('c', constructor, schema), *data)
        return _all(data, _eq(fields[0], _app(fn, argument), data[0]))
    code, encoded_ty = letter_codes(head)
    g, n = ('v', 'g', _fun(encoded_ty, ty)), ('v', 'n', encoded_ty)
    predicate = _bind(None, [g], _all([n], clause(_app(g, n))))
    choice = ('c', '@', _fun(_fun(g[2], BOOL), g[2]))
    add(head, ty, _app(choice, predicate, code))
    var = ('v', 'D', datum)
    right = _app(('c', 'LENGTH', _fun(fields[0], num)), _app(projection, var))
    members = ('c', 'source_lfpMembers', _fun(datum, num))
    add(*members[1:], _bind(None, [var], right))
    definitions = [r for r in plan['expected_exact_declaration_bindings'] if r['head'] in (head, members[1])]
    plan['expected_exact_declaration_bindings'] = definitions
    name, direct = [r['name'] for r in definitions]
    theorem = raw(_all([var], _eq(num, _app(members, var), right)))
    plan['expected_exact_exports'] = [dict(name='Fixture.CLOSED', quotation_sha256='fixture')]
    decl = raw(clause(projection))
    output = [['LFP_EXPORT', 'Fixture.CLOSED', '0', '0', theorem, theorem],
              ['LFP_HEAD', name, head, raw(clause(('v', head, ty)))],
              ['LFP_DECLARATION', name, '0', '0', decl, decl],
              ['LFP_DECLARATION', direct, '0', '0', theorem, theorem]]
    witnesses = types._witnesses(segment.DATUM, constructors)
    for label, witness in zip(segment.WITNESSES, witnesses, strict=True):
        output.append(['LFP_WITNESS', label, '0', '0', raw(witness)])
    table = dict(segment.pins.abbrevs.PRIOR)
    table[segment.pins.abbrevs.PIN] = segment.pins.abbrevs.PIN_TYPE
    events = []
    for item in records(units, table):
        row = [item[0].replace('NEXT_', segment.TAG), *item[1:]]
        if row[:2] == ['LFP_LOADING', segment.AUDITOR]:
            events.extend([row, *output, ['LFP_COMPLETE']])
        elif row[:2] == ['LFP_LOADING', segment.TERMINAL]:
            events.extend([row, ['LFP_END']])
        elif row[0] == 'LFP_UNITS':
            events.append(row + sorted(previous + units[:units.index(row[1])+1]))
        else:
            events.append(row)
    return old, new, plan, events, previous, units


class TypedAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = typed_fixture()

    def test_projection_and_witnesses(self):
        report = segment.audit_records(*self.inputs)
        delta = report['registrations']
        self.assertEqual(delta['new_types'], {'source_lfp_datum': 0})
        self.assertEqual((delta['new_constants'], delta['new_definitions']), (6, 4))
        self.assertEqual(delta['constructor_links'], {'SourceLfpDatum': '_700000'})
        self.assertEqual(list(report['witnesses']), segment.WITNESSES)
        self.assertEqual(len(report['exports']), 1)
        self.assertEqual(len(report['declarations']), 2)
        self.assertEqual(report['abbreviations']['snapshots'], 182)
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])

    def test_all_mandatory_and_closed(self):
        old, new, plan, rows, previous, units = self.inputs
        for label in ('LFP_LOADING', 'LFP_UNITS', 'LFP_EXPORT', 'LFP_HEAD', 'LFP_DECLARATION',
                      'LFP_WITNESS', 'LFP_COMPLETE', 'LFP_END', 'HABS_ROW', 'HABS_END'):
            pos = next(i for i, row in enumerate(rows) if row[0] == label)
            altered = rows[:pos] + rows[pos+1:]
            with self.subTest(missing=label), self.assertRaises(ValueError):
                segment.audit_records(old, new, plan, altered, previous, units)
            if label in ('LFP_EXPORT', 'LFP_WITNESS', 'LFP_DECLARATION'):
                for column in (2, 3):
                    altered = list(rows)
                    altered[pos] = list(rows[pos])
                    altered[pos][column] = '1'
                    with self.subTest(open=label, column=column), self.assertRaises(ValueError):
                        segment.audit_records(old, new, plan, altered, previous, units)
        witnesses = [i for i, row in enumerate(rows) if row[0] == 'LFP_WITNESS']
        altered = list(rows)
        altered[witnesses[0]] = rows[witnesses[0]][:-1] + [rows[witnesses[1]][-1]]
        with self.assertRaisesRegex(ValueError, 'datatype theorem'):
            segment.audit_records(old, new, plan, altered, previous, units)

    def test_primitive_delta_rejections(self):
        old, new, plan, rows, previous, units = self.inputs
        def fails(state):
            with self.assertRaises(ValueError):
                segment.audit_records(old, state, plan, rows, previous, units)
        for key in ('AXIOM', 'REWRITE'):
            altered = copy.deepcopy(new)
            altered['terms'][key].append({})
            fails(altered)
        for i in range(4):
            altered = copy.deepcopy(new)
            equation = altered['terms']['DEFINITION'][i]
            value = equation['alpha']
            equation['alpha'] = (value[0], value[1], value[1][2])
            fails(altered)
        altered = copy.deepcopy(new)
        altered['constant_rows'][:2] = reversed(altered['constant_rows'][:2])
        fails(altered)
        altered = copy.deepcopy(new)
        altered['constants']['_mk_source_lfp_datum'] = BOOL
        fails(altered)


if __name__ == '__main__':
    unittest.main()
