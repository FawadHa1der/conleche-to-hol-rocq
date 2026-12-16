"""Pinned-source and synthetic typed traces. These tests invoke no proof tools."""
import copy
import json
import unittest

from check_hol_stage3_delta import source_bindings
import hol_knot_abbrevs as abbr
import hol_knot_final as target
import hol_knot_tail_sources as tail
import hol_knot_types as types
from hol_stage2_inductives import _all, _app, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term
from test_hol_knot_abbrevs import records, state
from test_hol_knot_next_types import encode


def raw(tree):
    return encode(tree).encode().hex()


def delta(plan):
    """Use actual constructor/witness types and dummy ordinary equations.

    Only the registry order, datatype, and the six projections are exercised
    here. The enclosing replay still requires every original source parse.
    """
    new = state()
    new['types'].update(source_error=0, source_force_state=0, source_force_command=0, sum=2,
                        source_cached_state=0, recspace=1, source_pub_result=0)
    cs = new['constants']
    cs.update({'?': cs['!'], '==>': _fun(BOOL, BOOL, BOOL), 'T': BOOL})
    new.update(constant_rows=list(cs.items()), type_rows=list(new['types'].items()),
               terms={'AXIOM': [], 'REWRITE': [], 'DEFINITION': []})
    old = copy.deepcopy(new)

    def register(name, ty, body=None):
        cs[name] = ty
        new['constant_rows'].insert(0, (name, ty))
        if body:
            equation = _eq(ty, ('c', name, ty), body)
            new['terms']['DEFINITION'].insert(0, dict(free_variables=0, alpha=_alpha(equation)))

    fields = target.fields()
    calls = target.CALLS
    schema = _fun(*fields, calls)
    space = _type('recspace', _nested('prod', *fields))
    for d in plan['expected_exact_declaration_bindings']:
        head = d['head']
        if head == target.PROJECTIONS[0]:
            new['types'][target.NAME] = 0
            new['type_rows'].insert(0, (target.NAME, 0))
            register('_mk_' + target.NAME, _fun(space, calls))
            register('_dest_' + target.NAME, _fun(calls, space))
            register('_777', schema, types._body(target.NAME, 0, fields))
            register(target.CTOR, schema, ('c', '_777', schema))
        if head in target.PROJECTIONS:
            index = target.PROJECTIONS.index(head)
            arg = ('v', 'c', calls)
            x = ('v', 'x', fields[index])
            choose = ('c', '@', _fun(_fun(x[2], BOOL), x[2]))
            body = ('l', arg, _app(choose, ('l', x, ('c', 'T', BOOL))))
            register(head, _fun(calls, x[2]), body)
        else:
            register(head, BOOL, ('c', 'T', BOOL))
    pair = types._witnesses(target.NAME, [(target.CTOR, fields)])
    proofs = dict(zip(plan['expected_type_witnesses'], map(raw, pair), strict=True))
    return old, new, proofs


def accessors(wrong=False):
    result = {}
    fields = target.fields()
    args = [('v', n, ty) for n, ty in zip('abcdef', fields, strict=True)]
    value = _app(('c', target.CTOR, _fun(*fields, target.CALLS)), *args)
    for i, name in enumerate(target.PROJECTIONS):
        head = ('c', name, _fun(target.CALLS, fields[i]))
        rhs = args[2] if i == 1 and wrong else args[i]
        result[name] = raw(_all(args, _eq(fields[i], _app(head, value), rhs)))
    return result


def synthetic_trace(plan, prior):
    """Exercise the full protocol with closed stand-ins for original parses.

    This only tests record processing. Authentication of the observer that
    actually parses the source terms is an external replay responsibility.
    """
    old, new, proofs = delta(plan)
    selected = target.units(plan)
    table = {**abbr.PRIOR, abbr.PIN: abbr.PIN_TYPE, abbr.PACKET: abbr.PACKET_TYPE}
    stream = records(selected, table)
    art = {d['alpha'][1][2][1]: d for d in new['terms']['DEFINITION']}
    truth = ('c', 'T', BOOL)
    numeric = _type('num')

    def numeral(i):
        bits = ('c', '_0', numeric)
        for digit in format(i, 'b'):
            bits = _app(('c', 'BIT' + digit, _fun(numeric, numeric)), bits)
        return _app(('c', 'NUMERAL', _fun(numeric, numeric)), bits)

    def choice(name, ty, equation):
        code, domain = numeral(ord(name[-1])), numeric
        for ch in reversed(name[:-1]):
            pair = _type('prod', numeric, domain)
            code = _app(('c', ',', _fun(numeric, domain, pair)), numeral(ord(ch)), code)
            domain = pair
        fn = _fun(domain, ty)
        g, n = ('v', 'g', fn), ('v', 'n', domain)
        pred = ('l', g, _all([n], equation(_app(g, n))))
        return _app(('c', '@', _fun(_fun(fn, BOOL), fn)), pred, code)

    def calculation(head):
        if name not in target.PROJECTIONS:
            return _eq(BOOL, head, truth)
        args = types._variables(target.fields())
        i = target.PROJECTIONS.index(name)
        ctor = ('c', target.CTOR, new['constants'][target.CTOR])
        return _all(args, _eq(ty[2][1], _app(head, _app(ctor, *args)), args[i]))

    audit = [['FINAL_EXPORT', e['name'], '0', '0', raw(truth), raw(truth)]
             for e in plan['expected_exact_exports']]
    for d in plan['expected_exact_declaration_bindings']:
        name = d['head']
        ty = new['constants'][name]
        head = ('c', name, ty)
        if d['kind'] == 'new_recursive_definition':
            audit.append(['FINAL_HEAD', d['name'], name, raw(calculation(('v', name, ty)))])
            art[name]['alpha'] = _alpha(_eq(ty, head, choice(name, ty, calculation)))
        equation = raw(calculation(head))
        audit.append(['FINAL_DECLARATION', d['name'], '0', '0', equation, equation])
    audit.extend(['FINAL_WITNESS', key, '0', '0', value] for key, value in proofs.items())
    audit.append(['FINAL_COMPLETE'])
    events = []
    for event in stream:
        event[0] = event[0].replace('NEXT_', 'FINAL_')
        if event[0] == 'FINAL_UNITS':
            event.extend(sorted(prior + selected[:selected.index(event[1])+1]))
        events.append(event)
        if event == ['FINAL_LOADING', target.AUDITOR]:
            events.extend(audit)
        if event == ['FINAL_LOADING', target.TERMINAL]:
            events.append(['FINAL_END'])
    return old, new, plan, events, prior, selected


class FinalTargets(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(tail.base.read(tail.base.PLAN, tail.base.PLAN_SHA256, {}))
        cls.rows = cls.original['ordered_units']
        cls.prior = tail.planned_prefix(cls.rows, 1405)
        cls.plan = target.select(cls.prior)
        cls.data = delta(cls.plan)

    def source(self, i):
        row = self.rows[i-1]
        return tail.base.source_text(tail.base.local(row['host_source']).read_bytes(), row['unit'])

    def test_synthetic_final_protocol(self):
        trace = synthetic_trace(self.plan, self.prior)
        report = target.audit_records(*trace)
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])
        self.assertEqual(len(report['exports']), 77)
        self.assertEqual(len(report['declarations']), 67)
        self.assertEqual(len(report['witnesses']), 2)
        first = next(e for e in trace[3] if e[0] == 'FINAL_EXPORT')
        first[2] = '1'
        with self.assertRaisesRegex(ValueError, 'unexpected audit record'):
            target.audit_records(*trace)
        first[2] = '0'
        first[5] = raw(_eq(BOOL, ('c', 'T', BOOL), ('c', 'T', BOOL)))
        with self.assertRaisesRegex(ValueError, 'changed proposition'):
            target.audit_records(*trace)

    def test_exact_inventory(self):
        counts = tail.inventory()
        self.assertEqual(counts['last_row'], 1417)
        self.assertEqual(counts['origins_after_64'], 1353)
        self.assertEqual(counts['origins_after_1350'], 67)
        self.assertEqual(counts['roles'], dict(historical_prerequisite=19, source_only_prerequisite=35,
                                               new_target=13))
        self.assertEqual(counts['array_exports'], 449)
        self.assertEqual(len(counts['direct_proofs']), 22)
        self.assertEqual(counts['declarations'], dict(new_recursive_definition=86, new_definition=335))
        self.assertEqual(len(counts['datatypes']), 13)
        self.assertEqual(counts['generated_prelude']['bytes'], 15700)
        self.assertFalse(counts['proof_acceptance'] or counts['full_port_complete'])

    def test_special_source_forms(self):
        text, plain = self.source(1351)
        with self.assertRaisesRegex(ValueError, 'unaccounted binding'):
            tail.bindings(self.rows[1350], text, plain + ' new_axiom')
        text, _ = self.source(1368)
        with self.assertRaisesRegex(ValueError, 'different prelude'):
            tail.prelude(text.replace('[123;', '[124;', 1))
        text, plain = self.source(1393)
        with self.assertRaisesRegex(ValueError, 'committed relation'):
            tail.bindings(self.rows[1392], text.replace('source_actualCachedCommitted ', 'other '), plain)
        text, plain = self.source(1394)
        with self.assertRaisesRegex(ValueError, 'publication abbreviation'):
            tail.bindings(self.rows[1393], text.replace('num#source_pub_result', 'bool#source_pub_result'), plain)

    def test_target_bindings_and_preview(self):
        source_bindings(target.knot.CLOUD.parents[1] / 'hol-light', self.plan)
        self.assertEqual(self.plan['expected_exact_exports'][-1]['local_name'], 'SOURCE_ACTUAL_PROMISE_EAGER_RUN')
        out = target.preview()
        self.assertEqual([out[k] for k in ('sources', 'exact_exports', 'declarations', 'datatypes', 'witnesses')],
                         [13, 77, 67, 1, 2])
        self.assertFalse(out['proof_acceptance'] or out['full_port_complete'])
        observer = target.render(self.plan).decode()
        for row in self.plan['expected_exact_exports']:
            self.assertEqual(observer.count(f'("{row["name"]}", {json.dumps(row["quotation"])})'), 1)
        self.assertNotIn('NEXT_COMPLETE', observer)
        self.assertIn('FINAL_COMPLETE', observer)
        self.assertIn('HABS_ROW', target.continuation(self.plan).decode())

    def test_reject_target_substitution_and_missing_prerequisites(self):
        plan = copy.deepcopy(self.plan)
        claim = plan['expected_exact_exports'][0]
        claim.update(quotation='T', quotation_sha256=tail.sha('T'))
        with self.assertRaisesRegex(ValueError, 'changed target claim'):
            target.check_claims(plan, self.original)
        plan = copy.deepcopy(self.plan)
        plan['expected_exact_exports'].reverse()
        with self.assertRaisesRegex(ValueError, 'wrong export sequence'):
            target.check_claims(plan, self.original)
        with self.assertRaisesRegex(ValueError, 'preceding knot prefix'):
            target.select(self.prior[1:])

    def test_typed_callback_and_registry_order(self):
        old, new, proofs = self.data
        subset, plan, extra = target.ordinary_view(old, new, self.plan, proofs)
        self.assertEqual(len(subset['terms']['DEFINITION']), 67)
        self.assertEqual(subset['type_rows'], old['type_rows'])
        self.assertEqual(extra, ['_mk_source_promise_calls', '_dest_source_promise_calls', '_777',
                                 'SourcePromiseCalls'])
        self.assertFalse(plan['expected_type_bindings'])
        target.projections(new, accessors())

    def test_reject_well_typed_swapped_projection(self):
        _, new, _ = self.data
        swapped = accessors(True)
        _term(swapped[target.PROJECTIONS[1]], new['types'], new['constants'], 0)
        with self.assertRaisesRegex(ValueError, 'wrong projection source_promiseCallWhnf'):
            target.projections(new, swapped)

    def test_reject_ill_typed_accessor_and_wrong_witness(self):
        old, new, proofs = self.data
        bad = copy.deepcopy(new)
        bad['constants'][target.PROJECTIONS[0]] = _fun(target.CALLS, target.fields()[2])
        with self.assertRaisesRegex(ValueError, 'wrong projection'):
            target.projections(bad, accessors())
        keys = list(proofs)
        wrong = dict(proofs)
        wrong[keys[1]] = proofs[keys[0]]
        with self.assertRaisesRegex(ValueError, 'wrong callback witness'):
            target.ordinary_view(old, new, self.plan, wrong)

    def test_reject_changed_primitive_and_order(self):
        old, new, proofs = copy.deepcopy(self.data)
        new['constant_rows'][0], new['constant_rows'][1] = new['constant_rows'][1], new['constant_rows'][0]
        with self.assertRaisesRegex(ValueError, 'target constant sequence'):
            target.ordinary_view(old, new, self.plan, proofs)
        by_head = {d['alpha'][1][2][1]: d for d in new['terms']['DEFINITION']}
        body = by_head['_777']['alpha']
        by_head['_777']['alpha'] = (*body[:2], _alpha(types._body(target.NAME, 1, target.fields())))
        with self.assertRaisesRegex(ValueError, 'callback payload'):
            target.ordinary_view(old, new, self.plan, proofs)

    def test_reject_changed_publication_abbreviation(self):
        old, new, _ = self.data
        selected = target.units(self.plan)
        table = {**abbr.PRIOR, abbr.PIN: abbr.PIN_TYPE, abbr.PACKET: abbr.PACKET_TYPE}
        stream = records(selected, table)
        _, summary = abbr.audit(stream, old, new, selected, self.plan)
        self.assertEqual(summary['snapshots'], 16)
        event = next(x for x in stream if len(x) == 5 and x[3] == abbr.PACKET.encode().hex())
        event[-1] = raw(_nested('prod', BOOL, _type('source_pub_result'), _type('num')))
        with self.assertRaisesRegex(ValueError, 'wrong abbreviation expansion'):
            abbr.audit(stream, old, new, selected, self.plan)


if __name__ == '__main__':
    unittest.main()
