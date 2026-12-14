"""Pure finite-set review tests. No HOL execution or accepted registry fixture."""
from copy import deepcopy
from itertools import combinations
import json
import os
from pathlib import Path
import re
import sys
import unittest

import hol_set_audit as audit
import hol_set_sources as sets
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha


ARCHIVE = Path(os.environ.get('HOL_LIGHT_SOURCE_ARCHIVE',
                              json.loads(sets.RECOVERY.read_bytes())['archive']))
LOG = Path(os.environ.get('HOL_SET_AUDIT_LOG', ''))


def native(tree):
    """Encode the typed trees below using the structural native_export grammar."""
    kind, name, *rest = tree
    if kind in ('a', 'l'):
        return kind + '(' + native(name) + ')(' + native(rest[0]) + ')'
    atom = str(len(name)) + ':' + name
    if kind == 'var':
        return 'v' + atom
    if kind == 'con':
        return 't' + atom + '[' + ''.join(map(native, rest[0])) + ']'
    return kind + atom + native(rest[0])


def set_exports():
    """Transcribe the seven pinned sets.ml propositions independently of the log."""
    a, num = ('var', 'A'), _type('num')
    pred = _fun(a, BOOL)
    x, y, v, arg = [('v', name, a) for name in ('x', 'y', 'v', 't')]
    s, t, p = [('v', name, pred) for name in ('s', 't', 'p')]
    empty, insert = ('c', 'EMPTY', pred), ('c', 'INSERT', _fun(a, pred, pred))
    member = ('c', 'IN', _fun(a, pred, BOOL))
    finite = ('c', 'FINITE', _fun(pred, BOOL))
    card = ('c', 'CARD', _fun(pred, num))
    zero = _app(('c', 'NUMERAL', _fun(num, num)), ('c', '_0', num))
    added, holds = _app(insert, x, s), _app(member, x, s)
    size, finite_s = _app(card, s), _app(finite, s)
    next_size = _app(('c', 'COND', _fun(BOOL, num, num, num)),
                     holds, size, _app(('c', 'SUC', _fun(num, num)), size))

    # IN_ELIM_THM contains two set comprehensions, each used both via
    # membership and via direct application, then a predicate abstraction.
    gspec = ('c', 'GSPEC', _fun(pred, pred))
    spec = ('c', 'SETSPEC', _fun(a, BOOL, a, BOOL))
    big_p = ('v', 'P', _fun(_fun(BOOL, a, BOOL), BOOL))
    flag = ('v', 'p', BOOL)
    left = _app(gspec, _bind(None, [v], _app(big_p, _app(spec, v))))
    right = _app(big_p, _bind(None, [flag, arg], _join('/\\', flag, _eq(a, x, arg))))
    exists = _bind('?', [y], _app(spec, v, _app(p, y), y))
    simple = _app(gspec, _bind(None, [v], exists))

    def clause(var, lhs, rhs):
        return _all([var, x], _eq(BOOL, lhs, rhs))

    return {
        'EXTENSION': _all([s, t], _eq(BOOL, _eq(pred, s, t),
                                      _all([x], _eq(BOOL, holds, _app(member, x, t))))),
        'IN_ELIM_THM': _join('/\\', clause(big_p, _app(member, x, left), right),
                             clause(p, _app(member, x, simple), _app(p, x)),
                             clause(big_p, _app(left, x), right),
                             clause(p, _app(simple, x), _app(p, x)),
                             clause(p, _app(member, x, _bind(None, [y], _app(p, y))), _app(p, x))),
        'NOT_IN_EMPTY': _all([x], _app(('c', '~', _fun(BOOL, BOOL)), _app(member, x, empty))),
        'IN_INSERT': _all([x, y, s], _eq(BOOL, _app(member, x, _app(insert, y, s)),
                                         _join('\\/', _eq(a, x, y), holds))),
        'FINITE_EMPTY': _app(finite, empty),
        'FINITE_INSERT': _all([s, x], _eq(BOOL, _app(finite, added), finite_s)),
        'CARD_CLAUSES': _join('/\\', _eq(num, _app(card, empty), zero),
                              _all([x, s], _implies(finite_s, _eq(num, _app(card, added), next_size)))),
    }


def frees(tree):
    """Independent version of HOL's right-biased ordered free variables."""
    kind, left, right = tree
    if kind == 'c':
        return []
    if kind == 'v':
        return [tree]
    if kind == 'l':
        return [v for v in frees(right) if v != left]
    tail = frees(right)
    return [v for v in frees(left) if v not in tail] + tail


class Shapes(unittest.TestCase):
    def test_typed_export_pins(self):
        exports = set_exports()
        self.assertEqual(list(exports), sets.EXPORTS)
        self.assertEqual({'Hol_knot_sets.' + name: sets.digest(native(tree).encode('ascii'))
                          for name, tree in exports.items()}, audit.EXPORT_SHA256)

    def test_finite_is_closed(self):
        body, witnesses = audit.finite()
        self.assertEqual(frees(body), [])
        self.assertEqual(body[0], 'l')
        self.assertEqual(body[1][2], audit.SET)
        self.assertEqual(list(witnesses), ['Hol_knot_sets.FINITE_' + suffix
                                          for suffix in ('RULES', 'INDUCT', 'CASES')])
        for th in witnesses.values():
            self.assertEqual(frees(th), [])
        self.assertNotIn("'FINITE'", str(body))

    def test_finrec_specialization_and_clause_order(self):
        opened, public, closed = audit.finrec()
        self.assertEqual({t[1] for t in frees(opened)}, {'FINREC', 'f', 'a', 'b', 's', 'n'})
        self.assertEqual({t[1] for t in frees(public)}, {'f', 'a', 'b', 's', 'n'})
        self.assertEqual(frees(closed), [])
        first, second = public[1][2], public[2]
        expected = _join('/\\', _all(frees(first), first), _all(frees(second), second))
        self.assertEqual(_alpha(closed), _alpha(expected))
        self.assertNotEqual(_alpha(closed), _alpha(_all(frees(public), public)))


class Registry(unittest.TestCase):
    """Synthetic well-formed equation rows exercise order and suffix checks."""
    def setUp(self):
        self.old = dict(type_rows=[('bool', 0)], constant_rows=[('T', BOOL)],
                        terms={'AXIOM': [], 'REWRITE': [], 'DEFINITION': []})
        self.new = deepcopy(self.old)
        self.new['constants'] = {'T': BOOL}
        self.heads = ['a', 'b']
        for name in self.heads:
            self.new['constants'][name] = BOOL
            self.new['constant_rows'].insert(0, (name, BOOL))
            equation = _eq(BOOL, ('c', name, BOOL), ('c', 'T', BOOL))
            self.new['terms']['DEFINITION'].insert(0, dict(alpha=_alpha(equation), free_variables=0))

    def test_exact_order(self):
        rhs = audit._registry_delta(self.old, self.new, self.heads)
        self.assertEqual(list(rhs), ['b', 'a'])

    def test_rejects_changed_registries(self):
        for mutate in (
            lambda s: s['constant_rows'].reverse(),
            lambda s: s['constant_rows'].pop(),
            lambda s: s['type_rows'].append(('extra', 0)),
            lambda s: s['terms']['AXIOM'].append('extra'),
            lambda s: s['terms']['REWRITE'].append('extra'),
            lambda s: s['terms']['DEFINITION'].reverse(),
            lambda s: s['terms']['DEFINITION'].append('extra'),
            lambda s: s['terms']['DEFINITION'][0].update(free_variables=1),
            lambda s: s['constants'].update(a=_fun(BOOL, BOOL)),
        ):
            changed = deepcopy(self.new)
            mutate(changed)
            with self.assertRaises(ValueError):
                audit._registry_delta(self.old, changed, self.heads)


@unittest.skipUnless(ARCHIVE.is_file(), 'set HOL_LIGHT_SOURCE_ARCHIVE to the pinned release')
class Manifest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan, cls.source = sets.prepare(archive=ARCHIVE)

    def test_render(self):
        text = audit.render(self.plan).decode()
        self.assertNotIn('@@', text)
        for table in ('expected_exact_exports', 'expected_exact_declaration_bindings'):
            for row in self.plan[table]:
                name = row['name']
                self.assertEqual(text.count(f'("{name}", {json.dumps(row["quotation"])}, {name})'), 1)
        for name in self.plan['expected_inductive_bindings'][0]['witnesses']:
            self.assertEqual(text.count(f'("{name}", {name})'), 1)
        actual = re.findall(r'parse_as_infix\("(\w+)",\((\d+),"(\w+)"\)\)', self.source.decode())
        self.assertCountEqual([(n, int(k), a) for n, k, a in actual], audit.INFIXES)

    def test_rejects_weakened_tables(self):
        for key in ('expected_new_constants', 'expected_exact_exports',
                    'expected_exact_declaration_bindings', 'expected_inductive_bindings'):
            copy = deepcopy(self.plan)
            copy[key].pop()
            with self.assertRaisesRegex(ValueError, 'changed finite-set binding'):
                audit.render(copy)

    @unittest.skipUnless(LOG.is_file(), 'set HOL_SET_AUDIT_LOG for real trace mutation tests')
    def test_captured_trace(self):
        # Use a previously captured diagnostic without executing HOL. Change
        # one witness or binding at a time against the same decoded registries.
        lines = LOG.read_text().splitlines()
        old, new, report = audit.audit(lines, self.plan)
        self.assertEqual(report, json.loads(json.dumps(report, sort_keys=True)))
        self.assertEqual(report['exports'], audit.EXPORT_SHA256)
        self.assertFalse(report['proof_acceptance'])
        self.assertFalse(report['full_port_complete'])
        self.assertEqual(len(report['exports']), 7)
        self.assertEqual(len(report['declarations']), 26)
        records = [line.split('\t') for line in lines if line.startswith('HSET_')
                   and not line.startswith(('HSET_STATE', 'HSET_BEGIN', 'HSET_END'))]
        for kind in ('INFIX', 'EXPORT', 'FINREC', 'DECLARATION', 'WITNESS'):
            changed = deepcopy(records)
            record = next(r for r in changed if r[0] == 'HSET_' + kind)
            record[-1] = '00'
            with self.assertRaises(ValueError):
                audit.check_delta(old, new, self.plan, changed)

        # Keep names, order, closure and pairwise equality intact while
        # exchanging the two valid propositions at every pair of exports.
        indices = [i for i, r in enumerate(records) if r[0] == 'HSET_EXPORT']
        self.assertEqual(len(indices), 7)
        for i, j in combinations(indices, 2):
            changed = deepcopy(records)
            changed[i][-2:], changed[j][-2:] = records[j][-2:], records[i][-2:]
            with self.subTest(first=records[i][1], second=records[j][1]):
                with self.assertRaisesRegex(ValueError, 'wrong typed export'):
                    audit.check_delta(old, new, self.plan, changed)

        # The source and actual hashes must each match, even when only one
        # side was alpha-renamed and the two terms still compare equivalent.
        for side in (-2, -1):
            changed = deepcopy(records)
            record = next(r for r in changed if r[1] == 'Hol_knot_sets.NOT_IN_EMPTY')
            record[side] = bytes.fromhex(record[side]).replace(b'v1:x', b'v1:y').hex()
            with self.assertRaisesRegex(ValueError, 'wrong typed export'):
                audit.check_delta(old, new, self.plan, changed)

        for kind, width in [('HSET_DECLARATION', 2), ('HSET_WITNESS', 1)]:
            changed = deepcopy(records)
            first, second = [r for r in changed if r[0] == kind][:2]
            first[-width:], second[-width:] = second[-width:], first[-width:]
            with self.assertRaises(ValueError):
                audit.check_delta(old, new, self.plan, changed)


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    unittest.main()
