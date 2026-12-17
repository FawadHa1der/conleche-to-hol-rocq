"""Pinned source previews and synthetic event audits only. No HOL or compiler."""
from collections import Counter
import copy
import hashlib
import itertools
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import hol_knot_decoder_segment as segment
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_knot_abbrevs import records
from test_hol_knot_inductive import catalog, fixture, raw
from test_hol_knot_lfp_segment import letter_codes


def prior():
    return catalog(716, 1001) + [segment.irun.AUDITOR, segment.irun.TERMINAL]


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Source(unittest.TestCase):
    def test_full_extension(self):
        inputs = {}
        plan, files, units, opens = segment.extension(prior(), inputs)
        self.assertEqual((plan['first'], plan['last']), (716, 1001))
        self.assertEqual((len(units), len(opens), len(files)), (288, 286, 288))
        self.assertEqual(units, [*opens, segment.AUDITOR, segment.TERMINAL])
        self.assertEqual(len(plan['expected_exact_exports']), 776)
        decls = plan['expected_exact_declaration_bindings']
        self.assertEqual(Counter(d['kind'] for d in decls),
                         {'new_definition': 91, 'new_recursive_definition': 7})
        self.assertEqual([d['head'] for d in decls[:2]], ['c_unionTagged', 'c_unionSet'])
        self.assertEqual(units[-3], 'Source_case3_caller_decoder')
        self.assertFalse(plan['proof_acceptance'] or plan['full_port_complete'])
        self.assertEqual(segment.PROTOCOL, ('DECODER_', 'HABS_'))
        for key in ('inductive_bindings', 'type_bindings', 'type_witnesses', 'abbreviations'):
            self.assertEqual(plan['expected_' + key], [])
        candidates = plan['interface_plan']['source_visibility_candidates']
        self.assertEqual(candidates['Source_call_domain_reading']['resolution']['chosen'], 'Con_leche')
        self.assertEqual(6 + sum((len(list(g))+15)//16 for _, g in itertools.groupby(opens.values())), 284)
        for module in (segment, segment.irun, segment.sources, segment.irun.audit,
                       segment.irun.abbrevs, segment.terms, segment.knot):
            path = Path(module.__file__).resolve()
            self.assertEqual(inputs[str(path)], digest(path.read_bytes()))
        self.assertEqual(inputs[str(segment.knot.TEMPLATE)], segment.knot.PINS[segment.knot.TEMPLATE])
        for row in plan['ordered_sources']:
            src = row['source']
            unit = row['unit']
            self.assertEqual(inputs[str(segment.sources.base.local(src['path']))], src['sha256'])
            self.assertEqual(digest(files[unit.lower()+'.ml']), src['historical_sha256'])
            self.assertEqual(opens[unit], candidates[unit]['candidate_additional_opens'])
        observer = files[segment.AUDITOR.lower()+'.ml']
        control = segment.continuation(plan, units)
        self.assertEqual(files[segment.TERMINAL.lower()+'.ml'], b'let () = print_endline "DECODER_END"\n')
        self.assertEqual(digest((json.dumps(plan, indent=2, sort_keys=True)+'\n').encode()),
                         'ab852e0f4839641da1b38ab9296a8bc229bede53ad97c93109c8ef87261103a7')
        self.assertEqual(digest(observer),
                         'c4009d6da23f23e931d6d692fd6b49053a0e2f1995374d58504c0e80c1a790d3')
        self.assertEqual(digest(control),
                         '8e296e325189caa9c58827790896ac797fd5658b5c3cdf9fd343322719d34864')
        for marker in (b'if List.mem name [] then', b'else if current != prior then',
                       b'check_state ();\n    observe_relations name;', b'checked_abbrevs name;',
                       b'installer registry mismatch', b'emit_state "DECODER"'):
            self.assertIn(marker, control)
        self.assertNotIn(b'@@', observer + control)
        self.assertNotIn(b'check "RULES"', observer)
        for row in plan['expected_exact_exports'] + decls:
            self.assertIn(json.dumps(row['quotation']).encode(), observer)

    def test_range_prerequisites_and_pin_conflicts(self):
        registry = prior()
        for bad in (715, 1002, 716.0, True):
            with self.subTest(last=bad), self.assertRaises(ValueError):
                segment.extension(registry, {}, bad)
        for name in ('Source_fueled_run', 'Set_theory_tuple', segment.irun.AUDITOR):
            with self.subTest(missing=name), self.assertRaises(ValueError):
                segment.extension([x for x in registry if x != name], {}, 716)
        for unit in ('Source_union_rec', 'source_union_rec', segment.AUDITOR, segment.TERMINAL):
            with self.subTest(duplicate=unit), self.assertRaises(ValueError):
                segment.extension([unit, *registry], {}, 716)
        for item in (segment.__file__, segment.irun.__file__, segment.knot.TEMPLATE):
            with self.subTest(path=item), self.assertRaises(ValueError):
                segment.extension(registry, {str(Path(item).resolve()): '0'*64}, 716)

    def test_preserve_quotations_and_monitor_sites(self):
        plan, _, units, _ = segment.extension(prior(), {}, 716)
        quote = plan['expected_exact_exports'][0]
        quote['quotation'] += ' IRUN_EXAMPLE'
        quote['quotation_sha256'] = digest(quote['quotation'].encode())
        self.assertIn(b' IRUN_EXAMPLE', segment.render(plan))
        with self.assertRaisesRegex(ValueError, 'binding mismatch'):
            segment.sources.source_bindings(segment.sources.base.ROOT/'hol-light', plan)
        with self.assertRaises(ValueError):
            segment.continuation(plan, units[::-1])
        changed = segment.irun.continuation(plan, units).replace(b'observe_relations name;', b'')
        with patch.object(segment.irun, 'continuation', return_value=changed), self.assertRaises(ValueError):
            segment.continuation(plan, units)
        for field in ('inductive_bindings', 'type_bindings', 'type_witnesses', 'abbreviations'):
            with self.subTest(field=field), self.assertRaises(ValueError):
                segment.render(dict(plan, **{'expected_'+field: [{'order': 716}]}))


def synthetic(last=716):
    """Use the actual row 568 relation and closed toy equations at real registration positions."""
    irun = segment.irun
    earlier, _, _, _ = irun.extension(catalog(568, 568), {}, 568)
    _, old, proofs, _ = fixture(earlier)
    assert len(proofs) == 3
    new = copy.deepcopy(old)
    previous = prior()
    plan, _, units, _ = segment.extension(previous, {}, last)
    truth = ('c', 'T', BOOL)
    output = [['DECODER_EXPORT', row['name'], '0', '0', raw(truth), raw(truth)]
              for row in plan['expected_exact_exports']]
    for item in plan['expected_exact_declaration_bindings']:
        head = item['head']
        name = item['name']
        const = ('c', head, BOOL)
        theorem = raw(_eq(BOOL, const, truth))
        body = truth
        if item['kind'] == 'new_recursive_definition':
            code, ty = letter_codes(head)
            g, n = ('v', 'g', _fun(ty, BOOL)), ('v', 'n', ty)
            predicate = _bind(None, [g], _all([n], _eq(BOOL, _app(g, n), truth)))
            choice = ('c', '@', _fun(_fun(g[2], BOOL), g[2]))
            body = _app(choice, predicate, code)
            opened = raw(_eq(BOOL, ('v', head, BOOL), truth))
            output.append(['DECODER_HEAD', name, head, opened])
        new['constants'][head] = BOOL
        new['constant_rows'].insert(0, (head, BOOL))
        new['terms']['DEFINITION'].insert(0, dict(alpha=_alpha(_eq(BOOL, const, body)), free_variables=0))
        output.append(['DECODER_DECLARATION', name, '0', '0', theorem, theorem])
    events = []
    table = dict(irun.abbrevs.PRIOR)
    table[irun.abbrevs.PIN] = irun.abbrevs.PIN_TYPE
    for label, unit, *fields in records(units, table):
        row = [label.replace('NEXT_', 'DECODER_'), unit, *fields]
        if row == ['DECODER_LOADING', segment.AUDITOR]:
            events.extend([row, *output, ['DECODER_COMPLETE']])
        elif row == ['DECODER_LOADING', segment.TERMINAL]:
            events.extend([row, ['DECODER_END']])
        elif row[0] == 'DECODER_UNITS':
            events.append(row + sorted(previous + units[:units.index(unit)+1]))
        else:
            events.append(row)
    return old, new, plan, events, previous, units


class Audit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = synthetic()

    def test_complete_delta(self):
        report = segment.audit_records(*self.inputs)
        self.assertEqual((len(report['exports']), len(report['declarations'])), (4, 2))
        self.assertEqual(report['combined_registrations'],
                         dict(new_constants=2, new_definitions=2, auxiliaries=[], relations=[], types=[]))
        self.assertEqual(report['registrations']['declaration_bodies'],
                         dict(c_unionTagged='new_definition', c_unionSet='new_definition'))
        self.assertEqual(report['abbreviations']['snapshots'], 4)
        self.assertEqual(report['auxiliary_witnesses'], {})
        self.assertEqual(report['witnesses'], {})
        self.assertFalse(report['proof_acceptance'] or report['full_port_complete'])

    def test_recursive_observation(self):
        old, new, plan, rows, previous, units = synthetic(828)
        report = segment.audit_records(old, new, plan, rows, previous, units)
        self.assertEqual(report['registrations']['declaration_bodies']['source_teleAcc'],
                         'new_recursive_definition')
        position = next(i for i, row in enumerate(rows) if row[0] == 'DECODER_HEAD')
        with self.assertRaises(ValueError):
            segment.audit_records(old, new, plan, rows[:position]+rows[position+1:], previous, units)

    def test_extra_missing_and_open_records(self):
        old, new, plan, rows, previous, units = self.inputs

        def fails(changed):
            with self.assertRaises(ValueError):
                segment.audit_records(old, new, plan, changed, previous, units)

        for label in ('DECODER_LOADING', 'DECODER_UNITS', 'DECODER_EXPORT', 'DECODER_DECLARATION',
                      'DECODER_COMPLETE', 'DECODER_END', 'HABS_ROW', 'HABS_END'):
            pos = next(i for i, row in enumerate(rows) if row[0] == label)
            with self.subTest(missing=label):
                fails(rows[:pos] + rows[pos+1:])
            if label in ('DECODER_DECLARATION', 'DECODER_EXPORT'):
                for col in (2, 3):
                    fails(rows[:pos] + [[*rows[pos][:col], '1', *rows[pos][col+1:]]] + rows[pos+1:])
        pos = rows.index(['DECODER_COMPLETE'])
        for label in ('DECODER_REGISTER', 'DECODER_WITNESS', 'DECODER_RULES', 'IRUN_WITNESS'):
            with self.subTest(extra=label):
                fails(rows[:pos] + [[label, 'unexpected']] + rows[pos:])
        fails(rows + [['DECODER_END']])
        fails(rows[:-1] + [rows[-1][:-1]])
        fails([rows[0][:-1]+[raw(BOOL)]] + rows[1:])

    def test_kernel_and_inherited_relation(self):
        old, new, plan, rows, previous, units = self.inputs
        for field in ('AXIOM', 'REWRITE', 'DEFINITION'):
            bad = copy.deepcopy(new)
            bad['terms'][field].append({'alpha': (), 'free_variables': 0})
            with self.subTest(field=field), self.assertRaises(ValueError):
                segment.audit_records(old, bad, plan, rows, previous, units)
        for field in ('constant_rows', 'type_rows'):
            bad = copy.deepcopy(new)
            bad[field].insert(0, ('extra', BOOL if field == 'constant_rows' else 0))
            with self.subTest(field=field), self.assertRaises(ValueError):
                segment.audit_records(old, bad, plan, rows, previous, units)
        for i in range(3):
            bad = copy.deepcopy(new)
            eq = bad['terms']['DEFINITION'][i]
            eq['alpha'] = (*eq['alpha'][:2], ('c', 'F', BOOL))
            with self.subTest(equation=i), self.assertRaises(ValueError):
                segment.audit_records(old, bad, plan, rows, previous, units)
        # A matching corruption of the two snapshots cannot cancel out.
        before = copy.deepcopy(old)
        before['terms']['DEFINITION'][0] = bad['terms']['DEFINITION'][-1]
        with self.assertRaisesRegex(ValueError, 'inherited'):
            segment.audit_records(before, bad, plan, rows, previous, units)


if __name__ == '__main__':
    unittest.main()
