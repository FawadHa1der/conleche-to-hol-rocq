"""Pinned-source checks and negative synthetic traces. No HOL process or compiler."""
import copy
import json
import re
import unittest

import hol_knot_inductive as segment
import hol_knot_inductive_sources as s
import hol_knot_inductive_audit as a
import hol_knot_abbrevs as abbrevs
from hol_stage2_inductives import _alpha, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _term
from test_hol_knot_next_types import encode
from test_hol_knot_abbrevs import state


def catalog(first, last):
    rows = json.loads(s.base.PLAN.read_bytes())['ordered_units']
    needed = {u for r in rows[first-1:last] for u in r['dependency_units']}
    prior = {r['unit'] for r in rows[:first-1]}
    return sorted(prior | (needed - {r['unit'] for r in rows}))


def raw(tree):
    return encode(tree).encode().hex()


def fixture(plan):
    """Closed synthetic kernel-like delta using the independent term encoder."""
    new = state()
    new['types'].update(sum=2, source_mode=0, kdeclaration=0, source_error=0, source_calls=0,
                        source_full_env=0, source_split_group=0, source_indexed_env=0, recspace=1)
    constants = new['constants']
    t, u = ('var', 'T'), ('var', 'U')
    constants.update({'?': constants['!'], a.AND: _fun(BOOL, BOOL, BOOL), a.OR: _fun(BOOL, BOOL, BOOL),
                      '==>': _fun(BOOL, BOOL, BOOL), 'T': BOOL, 'CONS': _fun(t, _type('list', t), _type('list', t)),
                      'NIL': _type('list', t), 'INR': _fun(u, _type('sum', t, u)),
                      'source_pureKnot': _fun(a.MODE, a.NUM, a.CALLS),
                      'source_checkFullDecl': _fun(a.CALLS, a.PINS, a.FULL, a.DECL,
                                                   _type('sum', a.ERROR, a.FULL)),
                      'source_splitInstallDecl': _fun(a.CALLS, a.PINS, a.SPLIT, a.DECL,
                                                      _type('sum', a.TAGGED, a.SPLIT)),
                      'source_actualCachedInstallDecl': _fun(a.NUM, a.MODE, _fun(a.EXPR, BOOL),
                         _fun(a.EXPR, a.NUM, a.NUM), a.PINS, a.INDEXED, a.DECL,
                         _type('sum', a.TAGGED, a.INDEXED))})
    new.update(type_rows=list(new['types'].items()), constant_rows=list(constants.items()),
               terms={'AXIOM': [], 'DEFINITION': [], 'REWRITE': []})
    old = copy.deepcopy(new)
    proofs, bodies = {}, {}
    relations = {row['order']: row for row in plan['expected_inductive_bindings']}

    def define(n, ty, value=None):
        constants[n] = ty
        new['constant_rows'].insert(0, (n, ty))
        if value is not None:
            equation = _eq(ty, ('c', n, ty), value)
            new['terms']['DEFINITION'].insert(0, dict(free_variables=0, alpha=_alpha(equation)))

    for row in plan['ordered_sources']:
        i = row['order']
        if i == 1307:
            name = s.SPLIT
            new['types'][name] = 0
            new['type_rows'].insert(0, (name, 0))
            space = _type('recspace', _nested('prod', *a.FIELDS))
            define('_mk_' + name, _fun(space, a.PENDING))
            define('_dest_' + name, _fun(a.PENDING, space))
            ty = _fun(*a.FIELDS, a.PENDING)
            define('_500', ty, a.types._body(name, 0, a.FIELDS))
            define(a.CONSTRUCTOR, ty, ('c', '_500', ty))
            theorems = a.types._witnesses(name, [(a.CONSTRUCTOR, a.FIELDS)])
            proofs.update(zip(plan['expected_type_witnesses'], map(raw, theorems), strict=True))
        if i in relations:
            r = relations[i]
            ty, body, trio = a.relation(i)
            define(r['head'], ty, body)
            proofs.update(zip(r['witnesses'], map(raw, trio), strict=True))
            bodies[r['head']] = raw(_eq(ty, ('c', r['head'], ty), body))
        # Retain all original positions in the synthetic full-order test.
        for symbol in row['declaration_bindings']:
            name = next(d['head'] for d in plan['expected_exact_declaration_bindings'] if d['name'] == symbol)
            # The order-only fixture uses placeholders for these ordinary equations.
            define(name, constants.get(name, BOOL), ('c', 'T', BOOL))
    return old, new, proofs, bodies


def trace(plan, units, prior, proofs):
    """Synthetic successful one-relation trace with both parser monitors."""
    records = []

    def snap(phase):
        table = {**abbrevs.PRIOR, abbrevs.PIN: abbrevs.PIN_TYPE}
        for i, (name, ty) in enumerate(sorted(table.items())):
            records.append(['HABS_ROW', phase, str(i), name.encode().hex(), raw(ty)])
        records.append(['HABS_END', phase, str(len(table))])

    run, = plan['expected_inductive_bindings']
    rule = run['witnesses'][0]
    decoded = bytes.fromhex(proofs[rule]).decode()
    head = run['head']
    opened = decoded.replace(f'c{len(head)}:{head}', f'v{len(head)}:{head}').encode().hex()
    snap('BEFORE')
    for i, unit in enumerate(units):
        records.append(['IRUN_LOADING', unit])
        if unit == run['unit']:
            records.append(['IRUN_REGISTER', unit, *proofs.values()])
        if unit == segment.AUDITOR:
            for row in plan['expected_exact_exports']:
                records.append(['IRUN_EXPORT', row['name'], '0', '0', proofs[rule], proofs[rule]])
            records.append(['IRUN_HEAD', rule, run['head'], opened])
            records.append(['IRUN_RULES', rule, '0', '0', proofs[rule], proofs[rule]])
            records.extend(['IRUN_WITNESS', key, '0', '0', value] for key, value in proofs.items())
            records.append(['IRUN_COMPLETE'])
        if unit == segment.TERMINAL:
            records.append(['IRUN_END'])
        snap(unit)
        records.append(['IRUN_UNITS', unit, *sorted(prior + units[:i+1])])
    return records


class Inductive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = catalog(568, 1350)
        cls.plan = s.select(568, 1350, cls.prior)
        cls.one, _, cls.units, _ = segment.extension(cls.prior, {}, 568)
        cls.old, cls.new, cls.proofs, _ = fixture(cls.one)
        cls.records = trace(cls.one, cls.units, cls.prior, cls.proofs)
        cls.aux = copy.deepcopy(cls.plan)
        for row in cls.aux['ordered_sources']:
            row['declaration_bindings'] = []
        cls.aux['expected_exact_declaration_bindings'] = []
        cls.before, cls.after, cls.all_proofs, cls.bodies = fixture(cls.aux)

    def test_exact_sources_and_registrations(self):
        s.source_bindings(s.base.ROOT / 'hol-light', self.plan)
        self.assertEqual(len(self.plan['ordered_sources']), 783)
        self.assertEqual(len(self.plan['expected_exact_exports']), 2264)
        bindings = self.plan['expected_exact_declaration_bindings']
        self.assertEqual(sum(r['kind'] == 'new_recursive_definition' for r in bindings), 66)
        self.assertEqual(sum(r['kind'] == 'new_definition' for r in bindings), 277)
        self.assertEqual(len(self.plan['expected_inductive_bindings']), 4)
        self.assertEqual(len(a.names(self.plan)), 14)
        self.assertEqual(len(self.plan['expected_type_bindings']), 1)
        self.assertEqual([r['head'] for r in bindings if r['unit'] == 'Source_union_rec'], list(s.UNION))
        vis = self.plan['interface_plan']['source_visibility_candidates']
        self.assertEqual(vis['Source_call_domain_reading']['resolution']['chosen'], 'Con_leche')
        self.assertFalse(self.plan['proof_acceptance'] or self.plan['full_port_complete'])

    def test_observer_and_control(self):
        auditor = segment.render(self.plan).decode()
        control = segment.continuation(self.plan, self.units).decode()
        self.assertIn('previous_relations', control)
        self.assertIn('HABS_ROW', control)
        self.assertIn('IRUN_REGISTER', control)
        self.assertNotIn('@@', control + auditor)
        self.assertEqual(auditor.count('check "RULES" name'), 4)
        for row in self.plan['expected_inductive_bindings']:
            self.assertIn(json.dumps(row['quotation']), auditor)
            self.assertIn(json.dumps(row['unit']), control)
        for name in a.names(self.plan):
            self.assertEqual(auditor.count(f'("{name}", {name})'), 1)

    def test_arithmetic_support(self):
        rows = self.plan['ordered_sources']
        users = {row['order'] for row in rows if re.search(
            rb'\b(?:ARITH_RULE|(?:ASM_)?ARITH_TAC|LT_SUC_REFL)\b',
            s.base.local(row['source']['path']).read_bytes())}
        self.assertEqual(users, segment.ARITH_ROWS)
        self.assertEqual(segment.support(self.one), [])
        prior = catalog(1275, 1275)
        with self.assertRaisesRegex(ValueError, 'missing earlier arithmetic'):
            segment.extension(prior, {}, 1275, 1275)
        _, files, units, opens = segment.extension(prior + [segment.knot.ARITH_UNIT], {}, 1275, 1275)
        self.assertEqual(units[0], segment.ARITH)
        self.assertEqual(opens[units[1]][-1], segment.ARITH)
        self.assertEqual(files[segment.ARITH.lower() + '.ml'], segment.ARITHMETIC.read_bytes())

    def test_ranges_and_registry(self):
        for left, right in [(567, 568), (569, 568), (1350, 1351)]:
            with self.assertRaises(ValueError):
                s.select(left, right, self.prior)
        with self.assertRaisesRegex(ValueError, 'preceding knot prefix'):
            s.select(568, 568, set(self.prior) - {'Source_runtime_iota_shape'})
        with self.assertRaisesRegex(ValueError, 'unexpected abbreviation|outside abbreviation'):
            abbrevs._check_plan(dict(self.one, last=1351))

    def test_changed_source_quotation_or_unexpected_operation(self):
        row = json.loads(s.base.PLAN.read_bytes())['ordered_units'][567]
        data = s.base.local(row['host_source']).read_bytes()
        for altered in (data.replace(b'INR mid', b'INR out'), data.replace(b'run_cases', b'run_case'),
                        data + b'\nlet x = new_inductive_definition T;;',
                        data + b'\nlet x = new_axiom T;;', data + b'\nthe_inductive_definitions := [];;'):
            with self.assertRaises(ValueError):
                s.bindings(row, *s.base.source_text(altered, row['unit']))

    def test_changed_plan(self):
        for field in ('quotation', 'head', 'witnesses', 'unit'):
            altered = copy.deepcopy(self.one)
            altered['expected_inductive_bindings'][0][field] = 'forged'
            with self.subTest(field=field), self.assertRaises(ValueError):
                s.check_plan(altered)
        with self.assertRaises(ValueError):
            s.check_plan(dict(self.plan, expected_type_bindings=[]))

    def test_four_typed_closures_and_all_witnesses(self):
        reduced, plan, summary = a.ordinary_view(self.before, self.after, self.aux, self.all_proofs)
        self.assertEqual((summary['new_constants'], summary['new_definitions']), (8, 6))
        self.assertEqual(len(summary['relations']), 4)
        self.assertEqual(len(summary['types']), 1)
        self.assertEqual(len(reduced['terms']['DEFINITION']), 0)
        self.assertEqual(a.audit.check_delta(self.before, reduced, plan, {}, {})['new_constants'], 0)
        for row in self.aux['expected_inductive_bindings']:
            name = row['head']
            decoded = _term(self.bodies[name], self.after['types'], self.after['constants'], 0)
            self.assertEqual(decoded['alpha'][2], _alpha(a.relation(row['order'])[1]))

    def test_registration_order(self):
        old, new, proofs, _ = fixture(self.plan)
        reduced, _, summary = a.ordinary_view(old, new, self.plan, proofs)
        self.assertEqual((summary['new_constants'], summary['new_definitions']), (351, 349))
        self.assertEqual(len(reduced['terms']['DEFINITION']), 343)
        for table in [new['constant_rows'], new['terms']['DEFINITION']]:
            table[1], table[2] = table[2], table[1]
            with self.assertRaisesRegex(ValueError, 'sequence'):
                a.ordinary_view(old, new, self.plan, proofs)
            table[1], table[2] = table[2], table[1]

    def test_changed_primitive_bodies(self):
        for i in range(6):
            new = copy.deepcopy(self.after)
            row = new['terms']['DEFINITION'][i]
            row['alpha'] = (*row['alpha'][:2], ('c', 'T', BOOL))
            with self.subTest(index=i), self.assertRaises(ValueError):
                a.ordinary_view(self.before, new, self.aux, self.all_proofs)
        with self.assertRaisesRegex(ValueError, 'pending type'):
            a.ordinary_view(self.before, dict(self.after, type_rows=self.before['type_rows']),
                            self.aux, self.all_proofs)

    def test_changed_and_missing_witnesses(self):
        for key in self.all_proofs:
            altered = {**self.all_proofs, key: raw(('c', 'T', BOOL))}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'changed witness'):
                a.ordinary_view(self.before, self.after, self.aux, altered)
        with self.assertRaisesRegex(ValueError, 'witness sequence'):
            a.ordinary_view(self.before, self.after, self.aux, {})

    def test_synthetic_complete_stream(self):
        report = segment.audit_records(self.old, self.new, self.one, self.records, self.prior, self.units)
        self.assertEqual(len(report['exports']), 5)
        self.assertEqual(report['combined_registrations']['relations'], ['source_fueledRun'])
        self.assertEqual(report['abbreviations']['added'], [])
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])

    def test_missing_and_changed_events(self):
        for label in ('IRUN_LOADING', 'IRUN_REGISTER', 'IRUN_HEAD', 'IRUN_RULES', 'IRUN_WITNESS',
                      'IRUN_COMPLETE', 'IRUN_END', 'IRUN_UNITS', 'HABS_ROW'):
            events = copy.deepcopy(self.records)
            index = next(i for i, row in enumerate(events) if row[0] == label)
            events.pop(index)
            with self.subTest(label=label), self.assertRaises(ValueError):
                segment.audit_records(self.old, self.new, self.one, events, self.prior, self.units)
        for label, column in [('IRUN_REGISTER', 3), ('IRUN_RULES', 2), ('IRUN_WITNESS', 3),
                              ('IRUN_UNITS', 2), ('IRUN_HEAD', 2), ('IRUN_EXPORT', 4)]:
            events = copy.deepcopy(self.records)
            next(r for r in events if r[0] == label)[column] = raw(('c', 'T', BOOL))
            with self.subTest(label=label), self.assertRaises(ValueError):
                segment.audit_records(self.old, self.new, self.one, events, self.prior, self.units)

    def test_reject_other_registry_drift(self):
        for kind in ('REWRITE', 'AXIOM'):
            new = copy.deepcopy(self.new)
            new['terms'][kind].append(dict(alpha=('c', 'T', BOOL)))
            with self.assertRaisesRegex(ValueError, 'changed ' + kind):
                segment.audit_records(self.old, new, self.one, self.records, self.prior, self.units)
        with self.assertRaisesRegex(ValueError, 'unit sequence'):
            segment.audit_records(self.old, self.new, self.one, self.records, self.prior, self.units[::-1])


if __name__ == '__main__':
    unittest.main()
