#!/usr/bin/env python3
"""Audit the pinned sets.ml slice in a single HOL process.

Load the units from units_for_replay in insertion order. audit() consumes
the HSET records, returning decoded before/after states and a delta report.
The enclosing replay must authenticate the inputs, unit order and log, and
match both boundary states to its adjacent phases. No acceptance is granted.

With no flags, prepare the standalone diagnostic in memory. --execute runs
the bounded serial diagnostic. --log reviews an existing diagnostic log.
"""
import argparse
from collections import deque
import json
from pathlib import Path
import sys
import tempfile

import diagnose_hol_knot_arithmetic as arithmetic
import hol_set_sources as sets
import hol_stage2_linux_audit_v1 as terms
from check_hol_stage2_delta import check_declaration
from hol_knot_audit import _direct_head
from hol_knot_types import _definitions
from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies,
                                   _join, _type)
from hol_stage2_linux_audit_v1 import BOOL, require
from linux_job import exclusive_json, sha


TEMPLATE = Path(__file__).resolve().with_name('hol_set_audit.ml.in')
BEFORE = b"""open Hol_fast
let state = (axioms (),definitions (),basic_rewrites (),types (),constants ())
let operators = infixes ()
let abbrevs = type_abbrevs ()
"""
# Hash of the four binding tables from the exact extracted unit. Neither
# build-local paths nor the observed runtime registry enter these pins.
BINDINGS_SHA = 'c6577fa93434cdce9b15cb0c23baf5c0f5434dfa2cac8a80c38a0d9053665d88'
# SHA-256 of the native_export_term bytes, including every binder and type.
# The isolated Linux trace and the independent typed formulas in
# test_hol_set_audit.py agree on these values.
EXPORT_SHA256 = {
    'Hol_knot_sets.EXTENSION': '06d485b9f7f667c8305b43b879dd105db422c17227146b88773f55ee29d88671',
    'Hol_knot_sets.IN_ELIM_THM': '7fbaa5c14a1df09efeaa585ab246fc29d129e5664e42f000455a999ab0021482',
    'Hol_knot_sets.NOT_IN_EMPTY': '6d2b791fd45b495edf73a4df5ab6de9b3a981ed1822213cdcf870e47296c6f97',
    'Hol_knot_sets.IN_INSERT': 'ba0117593e09c7fbfbd3cfca139a535123e90f76289b98e776040fcdbe29921d',
    'Hol_knot_sets.FINITE_EMPTY': '9d03a6f4062c89a47ec5f617edfd14388dd242d6a5b08f03e80ab54089a97651',
    'Hol_knot_sets.FINITE_INSERT': 'bccdb7c6392eca1cb08ec97e82c93f823330313c6125eb963e662ae71a6d3ec6',
    'Hol_knot_sets.CARD_CLAUSES': 'ce64015b29f771d130e3fb705948aa95485fdd0e2a83d9f4a06fcd3571e6b411',
}
# printer.ml orders infixes by precedence, descending associativity and name.
INFIXES = [('IN', 11, 'right'), ('PSUBSET', 12, 'right'), ('SUBSET', 12, 'right'),
           ('UNION', 16, 'right'), ('DIFF', 18, 'left'), ('INTER', 20, 'right'),
           ('INSERT', 21, 'right'), ('DELETE', 21, 'left')]


def check_manifest(plan):
    tables = {key: plan[key] for key in (
        'expected_new_constants', 'expected_exact_exports',
        'expected_exact_declaration_bindings', 'expected_inductive_bindings')}
    data = json.dumps(tables, sort_keys=True, separators=(',', ':')).encode()
    require(plan['unit'] == sets.UNIT and plan['source_sha256'] == sets.UNIT_SHA
            and sets.digest(data) == BINDINGS_SHA, 'changed finite-set binding tables')


def render(plan):
    check_manifest(plan)

    def entry(row):
        name = row['name']
        return f'("{name}", {json.dumps(row["quotation"])}, {name})'

    inductive, = plan['expected_inductive_bindings']
    tables = {
        'EXPORTS': [entry(r) for r in plan['expected_exact_exports']],
        'DECLARATIONS': [entry(r) for r in plan['expected_exact_declaration_bindings']],
        'WITNESSES': [f'("{n}", {n})' for n in inductive['witnesses']],
        'INFIXES': [f'("{n}", ({k}, "{a}"))' for n, k, a in INFIXES],
    }
    text = TEMPLATE.read_text()
    for key, rows in tables.items():
        token = '@@' + key + '@@'
        require(text.count(token) == 1, 'missing or duplicate table ' + key)
        text = text.replace(token, ';\n'.join(rows))
    return text.encode()


def units_for_replay(pins):
    """Return the manifest and the three ordered ML unit sources."""
    plan, source = sets.prepare(pins)
    for path in (Path(__file__).resolve(), TEMPLATE):
        digest = sha(path)
        require(pins.setdefault(str(path), digest) == digest, 'conflicting pin ' + str(path))
    return plan, dict(hol_set_before=BEFORE, hol_knot_sets=source, hol_set_audit=render(plan))


A, B = ('var', 'A'), ('var', 'B')
SET = _fun(A, BOOL)
EMPTY = ('c', 'EMPTY', SET)
INSERT = ('c', 'INSERT', _fun(A, SET, SET))


def finite():
    """Reconstruct the canonical least relation and its three witnesses."""
    rel = _fun(SET, BOOL)
    pred, fin = ('v', 'P', rel), ('c', 'FINITE', rel)
    carrier, x, s = ('v', 'u', SET), ('v', 'x', A), ('v', 's', SET)
    added = _app(INSERT, x, s)

    def rules(p):
        return _join('/\\', _app(p, EMPTY),
                     _all([x, s], _implies(_app(p, s), _app(p, added))))

    # ind_defs.ml canonicalizes the two introduction heads to one variable.
    def cases(p):
        step = _join('/\\', _eq(SET, carrier, added), _app(p, s))
        return _join('\\/', _eq(SET, carrier, EMPTY), _bind('?', [x, s], step))

    candidate, holds = _app(pred, carrier), _app(fin, carrier)
    closure = _all([carrier], _implies(cases(pred), candidate))
    body = _bind(None, [carrier], _all([pred], _implies(closure, candidate)))
    induction = _all([pred], _implies(rules(pred), _all([carrier], _implies(holds, candidate))))
    return body, {
        'Hol_knot_sets.FINITE_RULES': rules(fin),
        'Hol_knot_sets.FINITE_INDUCT': induction,
        'Hol_knot_sets.FINITE_CASES': _all([carrier], _eq(BOOL, holds, cases(fin))),
    }


def finrec():
    """Build the original open clauses and their separate universal closures."""
    num = _type('num')
    op = _fun(A, B, B)
    signature = _fun(op, B, SET, B, num, BOOL)
    zero = _app(('c', 'NUMERAL', _fun(num, num)), ('c', '_0', num))
    f, s, n, x = ('v', 'f', op), ('v', 's', SET), ('v', 'n', num), ('v', 'x', A)
    a, b, c = [('v', name, B) for name in 'abc']
    suc = _app(('c', 'SUC', _fun(num, num)), n)
    member = _app(('c', 'IN', _fun(A, SET, BOOL)), x, s)
    delete = _app(('c', 'DELETE', _fun(SET, A, SET)), s, x)

    def clauses(kind):
        rec = (kind, 'FINREC', signature)
        base = _join('/\\', _eq(SET, s, EMPTY), _eq(B, a, b))
        step = _join('/\\', member, _app(rec, f, b, delete, c, n), _eq(B, a, _app(f, x, c)))
        return (_eq(BOOL, _app(rec, f, b, s, a, zero), base),
                _eq(BOOL, _app(rec, f, b, s, a, suc), _bind('?', [x, c], step)))

    # frees uses right-biased union. The last occurrences in the two
    # clauses determine these distinct binder orders (recursion.ml:108–114).
    base, step = clauses('c')
    return (_join('/\\', *clauses('v')), _join('/\\', base, step),
            _join('/\\', _all([f, s, a, b], base), _all([b, s, n, a, f], step)))


def _registry_delta(old, new, heads):
    for key in ('AXIOM', 'REWRITE'):
        require(old['terms'][key] == new['terms'][key], 'changed ' + key)
    require(old['type_rows'] == new['type_rows'], 'changed set type registry')
    n = len(heads)
    constants = new['constant_rows']
    require(constants[n:] == old['constant_rows']
            and [name for name, _ in constants[:n]] == heads[::-1],
            'unexpected set constant order or changed prior constants')
    definitions = new['terms']['DEFINITION']
    require(definitions[n:] == old['terms']['DEFINITION'], 'changed prior definitions')
    rhs = _definitions(definitions[:n], new['constants'])
    require(list(rhs) == heads[::-1], 'unexpected set definition order')
    return rhs


def _take(records, *prefix, extra=0):
    require(records and records[0][:len(prefix)] == list(prefix)
            and len(records[0]) == len(prefix) + extra,
            'expected finite-set record ' + ' '.join(prefix))
    return records.popleft()[len(prefix):]


def check_delta(old, new, plan, records):
    """Verify ordered HSET records against two validate_full_state results."""
    check_manifest(plan)
    heads = plan['expected_new_constants']
    rhs = _registry_delta(old, new, heads)
    body, witnesses = finite()
    require(rhs['FINITE'] == terms._alpha(body), 'incorrect FINITE primitive closure')
    records = deque(records)
    for name, precedence, side in INFIXES:
        _take(records, 'HSET_INFIX', name, str(precedence), side)

    def decode(raw, free=0):
        return terms._term(raw, new['types'], new['constants'], free)

    def pair(kind, row):
        expected, actual = (decode(raw) for raw in _take(
            records, 'HSET_' + kind, row['name'], '0', '0', extra=2))
        terms._same(expected, actual, 'changed conclusion ' + row['name'])
        if kind == 'EXPORT':
            require(expected['sha256'] == actual['sha256'] == EXPORT_SHA256[row['name']],
                    'wrong typed export ' + row['name'])
        return actual

    exports, declarations = {}, {}
    for row in plan['expected_exact_exports']:
        exports[row['name']] = pair('EXPORT', row)['sha256']
    opened, public, closed = finrec()
    for row in plan['expected_exact_declaration_bindings']:
        name = row['head']
        if name == 'FINREC':
            left, right = _take(records, 'HSET_FINREC', row['name'], '0', '5', extra=2)
            require(decode(left, 6)['alpha'] == terms._alpha(opened)
                    and decode(right, 5)['alpha'] == terms._alpha(public),
                    'incorrect open FINREC clauses')
        actual = pair('DECLARATION', row)
        if name == 'FINREC':
            require(actual['alpha'] == terms._alpha(closed), 'incorrect FINREC generalization')
        else:
            _direct_head(name, actual['alpha'], new['constants'][name])
        check_declaration(name, row['kind'], actual['hex'], rhs[name], new)
        declarations[row['name']] = actual['sha256']
    for name, formula in witnesses.items():
        raw, = _take(records, 'HSET_WITNESS', name, '0', '0', extra=1)
        require(decode(raw)['alpha'] == terms._alpha(formula), 'wrong witness ' + name)
    require(not records, 'unexpected trailing set records')
    return dict(exports=exports, declarations=declarations, witnesses=list(witnesses),
                new_constants=heads, new_definitions=len(rhs), new_types=[],
                infixes=[list(item) for item in INFIXES],
                proof_acceptance=False, full_port_complete=False)


def _state(records, phase):
    rows = {'TERM': [], 'TYPE': [], 'CONSTANT': []}
    for key in rows:
        while records and records[0][:3] == ['HSET_STATE', phase, key]:
            rows[key].append(records.popleft()[3:])
    state = terms.validate_full_state(rows)
    counts = [len(x) for x in state['terms'].values()] + [len(rows['TYPE']), len(rows['CONSTANT'])]
    _take(records, 'HSET_STATE_END', phase, *map(str, counts))
    return state


def audit(lines, plan):
    """Read the standalone or combined audit and return both boundary states."""
    records = deque(line.split('\t') for line in lines if line.startswith('HSET_'))
    _take(records, 'HSET_BEGIN')
    old = _state(records, 'BEFORE')
    tables = []
    while records and records[0][0] != 'HSET_STATE':
        tables.append(records.popleft())
    new = _state(records, 'AFTER')
    _take(records, 'HSET_END')
    require(not records, 'unexpected extra set audit records')
    return old, new, check_delta(old, new, plan, tables)


def prepare(root):
    pins, _, _ = arithmetic.prepare(root, False)
    plan, units = units_for_replay(pins)
    return plan, pins, units


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sets.RECOVERY.parents[3] / '.proof-native')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--execute', action='store_true')
    mode.add_argument('--log', type=Path, help='review a previous HSET diagnostic log')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    if args.log:
        plan, _ = sets.prepare()
        lines = args.log.read_text().splitlines()
    else:
        root = args.proof_root.resolve(strict=True)
        plan, pins, units = prepare(root)
        print('Prepared the finite-set library and registration audit.', flush=True)
        if not args.execute:
            return
        directory = root / 'hol-set-audit-diagnostics'
        directory.mkdir(exist_ok=True)
        build = Path(tempfile.mkdtemp(dir=directory))
        print(build, flush=True)
        for name in ('home', 'tmp'):
            (build / name).mkdir()
        for name, data in units.items():
            path = build / (name + '.ml')
            path.write_bytes(data)
            pins[str(path)] = sets.digest(data)
        exclusive_json(build / 'trial.json', plan)
        lines = arithmetic.run_trial(root, build, pins, list(units))
    _, _, report = audit(lines, plan)
    if args.execute:
        exclusive_json(build / 'registration-diagnostic.json', report)
    print('Checked 27 definitions, 3 inductive witnesses and 7 exports. No proof credit.')


if __name__ == '__main__':
    main()
