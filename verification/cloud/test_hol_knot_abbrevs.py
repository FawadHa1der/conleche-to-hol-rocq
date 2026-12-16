"""Static source tests and adversarial synthetic traces. No proof execution."""
import copy
import json
import unittest

import hol_knot_abbrevs as a
import hol_knot_after as segment
import hol_knot_after_sources as s
import hol_knot_after_render as render
import hol_knot_audit as audit
import hol_knot_types as types
from hol_stage2_inductives import _all, _app, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL
from replay_hol_stage3 import CONTINUE
from test_hol_knot_next_types import encode


def select(first=167, last=567):
    rows = json.loads(s.PLAN.read_bytes())['ordered_units']
    known = {r['unit'] for r in rows[:first-1]}
    needed = {u for r in rows[first-1:last] for u in r['dependency_units']}
    return s.select(first, last, known | (needed - {r['unit'] for r in rows}))


def variables(offset):
    return [('var', '?' + str(offset + i)) for i in range(25)]


def state():
    arities = {t: 0 for t in ('bool', 'num', 'char', 'kexpr', 'kname', 'constant_info',
                              'source_proj_table', 'V', 'kenv', 'klevel', 'source_lfp_datum')}
    arities.update(fun=2, list=1, prod=2)
    t, u = ('var', 'T'), ('var', 'U')
    constants = {render.HEAD: a.constructor_scheme(variables(50)),
                 '!': _fun(_fun(t, BOOL), BOOL), '=': _fun(t, t, BOOL),
                 ',': _fun(t, u, _type('prod', t, u))}
    for name, field in a.FIELDS.items():
        constants[name] = _fun(a.PIN_TYPE, field)
    for suffix, ty in [('DeclPin', a.EXPR), ('CertProofs', a.PROOFS), ('TypePins', a.TYPES)]:
        constants['source_divMod' + suffix] = _fun(a.PIN_TYPE, a.NAME, ty)
    return dict(types=arities, constants=constants)


def records(units, prior=None):
    """Build genuine type encodings, including prior abbreviations."""
    def snapshot(phase):
        for i, (key, ty) in enumerate(sorted(table.items())):
            yield ['HABS_ROW', phase, str(i), key.encode().hex(), encode(ty).encode().hex()]
        yield ['HABS_END', phase, str(len(table))]
    table = dict(a.PRIOR if prior is None else prior)
    result = list(snapshot('BEFORE'))
    for unit in units:
        result.append(['NEXT_LOADING', unit])
        if unit == s.PIN_UNIT:
            table[a.PIN] = a.PIN_TYPE
        if unit == 'Auditor':
            result.append(['NEXT_COMPLETE'])
        result.extend(snapshot(unit))
        result.append(['NEXT_UNITS', unit])
    return result


def declaration(fields, wrong=False):
    """Construct a closed test equation, using independent tuple construction."""
    args = [('v', 'p' + str(i), ty) for i, ty in enumerate(fields)]

    def pair(left, right):
        (l, lt), (r, rt) = left, right
        ty = _type('prod', lt, rt)
        return _app(('c', ',', _fun(lt, rt, ty)), l, r), ty

    def nested(parts):
        value = parts[-1]
        for part in reversed(parts[:-1]):
            value = pair(part, value)
        return value

    typed = list(zip(args, fields, strict=True))
    pieces = [nested([typed[i], typed[i+8], typed[i+16]]) for i in range(1, 9)]
    result, rt = nested([typed[0], *pieces])
    head = ('c', render.HEAD, _fun(*fields, rt))
    body = _eq(rt, _app(head, *args), result)
    if wrong:
        args[0], args[1] = args[1], args[0]
    return encode(_all(args, body)).encode().hex()


class Abbreviations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select()
        cls.slice = select(167, 167)
        cls.units = [s.PIN_UNIT, 'Auditor']
        cls.events = records(cls.units)

    def test_source_totals_and_slice(self):
        self.assertEqual(len(self.plan['ordered_sources']), 401)
        self.assertEqual(len(self.plan['expected_exact_exports']), 1580)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 222)
        self.assertEqual(len(self.plan['expected_type_witnesses']), 2)
        self.assertEqual(self.plan['expected_abbreviations'], self.slice['expected_abbreviations'])
        self.assertEqual(len(self.slice['expected_exact_declaration_bindings']), 30)
        self.assertFalse(self.plan['proof_acceptance'])
        self.assertFalse(self.plan['full_port_complete'])
        with self.assertRaisesRegex(ValueError, 'row range'):
            select(167, 568)

    def test_append_after_166(self):
        rows = json.loads(s.PLAN.read_bytes())['ordered_units']
        needed = {u for r in rows[166:197] for u in r['dependency_units']}
        prior = {r['unit'] for r in rows[:166]} | (needed - {r['unit'] for r in rows})
        plan, files, units, opens = segment.extension(sorted(prior), {}, 197)
        self.assertEqual(len(plan['expected_exact_exports']), 155)
        self.assertEqual(len(plan['expected_exact_declaration_bindings']), 60)
        self.assertEqual((len(files), len(units), len(opens)), (33, 33, 31))
        control = segment.continuation(units)
        self.assertIn(b'PINS_BEGIN', control)
        self.assertIn(b'HABS_ROW', control)
        self.assertIn(b'emit_state "PINS"', control)
        self.assertNotIn(b'@@LOADS@@', control)
        auditor = files[segment.AUDITOR.lower() + '.ml']
        self.assertIn(b'PINS_PIN_PARSE', auditor)
        for row in plan['expected_exact_exports'] + plan['expected_exact_declaration_bindings']:
            self.assertIn(json.dumps(row['quotation']).encode(), auditor)
        with self.assertRaisesRegex(ValueError, 'wrong unit sequence'):
            segment.audit_records({}, {}, plan, [], sorted(prior), units[::-1])

    def test_resolution_and_export_positions(self):
        visibility = self.plan['interface_plan']['source_visibility_candidates']
        resolutions = {k: r['resolution']['chosen'] for k, r in visibility.items() if 'resolution' in r}
        self.assertEqual(resolutions, {**dict.fromkeys(s.SHARED, 'Source_trust_stage'), s.LOCAL: s.LOCAL})
        text = render.render(self.plan).decode()
        array = text.split('let actual_exports = List.concat [')[1].split('let declarations = [')[0]
        for unit, name in s.DIRECT.items():
            self.assertEqual(array.count(f'[("{unit}.{name}", {unit}.{name})]'), 1)
        positions = [array.index(row['unit'] + '.') for row in self.plan['ordered_sources']]
        self.assertEqual(positions, sorted(positions))
        self.assertEqual(text.count('NEXT_PIN_PARSE'), 1)
        equations = {r['name']: r['head'] for r in self.plan['expected_exact_declaration_bindings']}
        self.assertEqual({k: equations[k] for k in s.HEADS}, s.HEADS)

    def test_type_and_registrations_534(self):
        key = 'source_lfp_datum'
        row, = self.plan['expected_type_bindings']
        position, unit, digest, constructors = types._schemas()[key]
        self.assertEqual((position, unit, digest), (534, row['unit'], row['quotation_sha256']))
        ((name, fields),) = constructors
        self.assertEqual((name, len(fields)), ('SourceLfpDatum', 15))
        self.assertEqual(fields[-1], _fun(_fun(a.NAME, a.NUM), a.NUM, a.NUM,
                                          _type('list', _type('V')), _type('V')))
        names = audit._registration_order(self.plan, {name: '_700000'})
        self.assertEqual(len(names), 226)
        i = names.index('source_lfpNames')
        self.assertEqual(names[i-4:i], ['_mk_' + key, '_dest_' + key, '_700000', name])

    def test_source_rejection(self):
        row = json.loads(s.PLAN.read_bytes())['ordered_units'][166]
        source, plain = s.source_text(s.local(row['host_source']).read_bytes(), s.PIN_UNIT)
        with self.assertRaisesRegex(ValueError, 'registration'):
            s.bindings(row, source.replace('num list#', 'kexpr list#'), plain)
        with self.assertRaisesRegex(ValueError, 'count'):
            s.bindings(row, source, plain + '\nnew_type_abbrev')
        with self.assertRaisesRegex(ValueError, 'removal'):
            s.bindings(row, source, plain + '\nremove_type_abbrev')
        p = copy.deepcopy(self.slice)
        p['expected_abbreviations'][0]['quotation'] += ' '
        with self.assertRaisesRegex(ValueError, 'declaration'):
            a.audit(self.events, state(), state(), self.units, p)

    def test_instrument_and_audit(self):
        control = CONTINUE.replace('STAGE3_', 'NEXT_')
        augmented = a.instrument(control)
        self.assertLess(augmented.index('checked_abbrevs "BEFORE"'), augmented.index('let load'))
        self.assertLess(augmented.index('Dynlink.loadfile'), augmented.index('checked_abbrevs name'))
        with self.assertRaisesRegex(ValueError, 'monitor site'):
            a.instrument(augmented)
        remaining, report = a.audit(self.events, state(), state(), self.units, self.slice)
        self.assertEqual(remaining, [r for r in self.events if r[0].startswith('NEXT_')])
        self.assertEqual(report['added'], [a.PIN])
        self.assertEqual(report['snapshots'], 3)
        self.assertEqual(len(a.FIELDS), 25)
        self.assertFalse(report['full_port_complete'])

    def test_other_segments_do_not_register_again(self):
        for position in [166, 168]:
            plan = select(position, position)
            units = [plan['ordered_sources'][0]['unit']]
            table = dict(a.PRIOR)
            if position == 168:
                table[a.PIN] = a.PIN_TYPE
            data = records(units, table)
            _, report = a.audit(data, state(), state(), units, plan)
            self.assertEqual(report['added'], [])
            self.assertEqual(report['final_names'], sorted(table))

    def test_reject_registry_corruption(self):
        def rejected(events):
            with self.assertRaises(ValueError):
                a.audit(events, state(), state(), self.units, self.slice)
        for index in range(len(self.events)):
            if self.events[index][0].startswith('HABS_'):
                with self.subTest(dropped=index):
                    rejected(self.events[:index] + self.events[index+1:])
        for index, row in enumerate(self.events):
            if row[0] == 'HABS_ROW':
                data = copy.deepcopy(self.events)
                data[index][-1] = encode(a.PROOFS).encode().hex()
                rejected(data)
        rejected([self.events[1], self.events[0], *self.events[2:]])
        rejected(self.events + [self.events[0]])
        rejected(records(self.units, {**a.PRIOR, a.PIN: a.PIN_TYPE}))
        wrong = state()
        wrong['types'][a.PIN] = 0
        with self.assertRaisesRegex(ValueError, 'kernel type'):
            a.audit(self.events, state(), wrong, self.units, self.slice)

    def test_reject_accessor_and_tuple_corruption(self):
        wrong = state()
        wrong['constants']['source_natPin_divProofs'] = _fun(a.PIN_TYPE, a.EXPR)
        with self.assertRaisesRegex(ValueError, 'wrong pin projection'):
            a.audit(self.events, state(), wrong, self.units, self.slice)
        wrong = state()
        fields = variables(50)
        wrong['constants'][render.HEAD] = _fun(*fields, _nested('prod', *fields))
        with self.assertRaisesRegex(ValueError, 'product layout'):
            a.audit(self.events, state(), wrong, self.units, self.slice)
        fields[-1] = fields[0]
        with self.assertRaisesRegex(ValueError, '25 distinct'):
            a.constructor_scheme(fields)

    def test_verify_25_variable_renaming(self):
        original, actual = declaration(variables(1)), declaration(variables(50))
        parsed = ['NEXT_PIN_PARSE', render.CONSTRUCTOR, original]
        target = ['NEXT_DECLARATION', render.CONSTRUCTOR, '0', '0', actual, actual]
        rest, result = render.verify_pin_parse([parsed, target], state(), self.slice)
        self.assertEqual(rest, [target])
        self.assertEqual(len(result['mapping']), 25)
        for events in ([target], [parsed, parsed, target], [target, parsed]):
            with self.assertRaises(ValueError):
                render.verify_pin_parse(events, state(), self.slice)
        parsed[-1] = declaration(variables(1), wrong=True)
        with self.assertRaisesRegex(ValueError, 'parse mismatch'):
            render.verify_pin_parse([parsed, target], state(), self.slice)


if __name__ == '__main__':
    unittest.main()
