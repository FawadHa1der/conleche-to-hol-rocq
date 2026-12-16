"""Reconstruct the four least relations and check the full extension order.

The enclosing runner must authenticate the selected inputs, executable,
ordered stream and both decoded kernel states. No proof process is run here.
"""
import re

import hol_knot_audit as audit
import hol_knot_inductive_sources as sources
import hol_knot_types as types
from hol_knot_abbrevs import PIN_TYPE
from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies,
                                   _join, _nested, _type)
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, _same_terms, require
import replay_hol_knot as knot

NUM, EXPR, DECL = map(_type, ('num', 'kexpr', 'kdeclaration'))
MODE, CALLS, ERROR = map(_type, ('source_mode', 'source_calls', 'source_error'))
DECLS = _type('list', DECL)
PINS = _type('list', PIN_TYPE)
FULL = _type('source_full_env')
PENDING = _type(sources.SPLIT)
SPLIT = _nested('prod', NUM, FULL, _type('list', PENDING))
INDEXED = _nested('prod', NUM, _type('source_indexed_env'), _type('list', PENDING))
TAGGED = _type('prod', ERROR, NUM)
FIELDS = (_type('source_split_group'), NUM, NUM)
CONSTRUCTOR = 'SourceSplitPending'
AND, OR = '/\\', '\\/'


def relation(index):
    """Typed source rules, induction and cases, independently of the registry."""
    _, name, _, _ = sources.SPECS[index]
    mode, fuel = ('v', 'mode', MODE), ('v', 'fuel', NUM)
    calls, pins = ('v', 'calls', CALLS), ('v', 'pins', PINS)
    exclusive = ('v', 'exclusive', _fun(EXPR, BOOL))
    key = ('v', 'key', _fun(EXPR, NUM, NUM))
    # The cached installer takes its fuel as a parameter to the entire run.
    # The two pure fueled runs quantify fuel independently at every CONS.
    step_fuel = []
    if index == 1349:
        params = [fuel, mode, exclusive, key, pins]
        arguments, argtypes = params, [v[2] for v in params]
        installer, state, error = 'source_actualCachedInstallDecl', INDEXED, TAGGED
    else:
        params = [calls, pins] if index == 1308 else [mode, pins]
        if index != 1308:
            step_fuel = [fuel]
            calls = _app(('c', 'source_pureKnot', _fun(MODE, NUM, CALLS)), mode, fuel)
        arguments, argtypes = [calls, pins], [CALLS, PINS]
        if index == 568:
            installer, state, error = 'source_checkFullDecl', FULL, ERROR
        else:
            installer, state, error = 'source_splitInstallDecl', SPLIT, TAGGED

    result = _type('sum', error, state)
    step = ('c', installer, _fun(*argtypes, state, DECL, result))
    ty = _fun(*(v[2] for v in params), DECLS, state, state, BOOL)
    run, candidate = ('c', name, ty), ('v', 'R', ty)
    start, mid, end = [('v', n, state) for n in ('start', 'mid', 'end')]
    seq, decl, ds = ('v', 'seq', DECLS), ('v', 'decl', DECL), ('v', 'ds', DECLS)
    nil = ('c', 'NIL', DECLS)
    cons = _app(('c', 'CONS', _fun(DECL, DECLS, DECLS)), decl, ds)
    ok = _eq(result, _app(step, *arguments, start, decl),
             _app(('c', 'INR', _fun(state, result)), mid))
    args = params + [seq, start, end]

    def rules(r):
        nil_case = _all(params + [start], _app(r, *params, nil, start, start))
        step_case = _implies(_join(AND, ok, _app(r, *params, ds, mid, end)),
                             _app(r, *params, cons, start, end))
        return _join(AND, nil_case,
                     _all(params + [decl, ds, start, mid, end] + step_fuel, step_case))

    def cases(r):
        # ind_defs.ml canonicalize_clause substitutes the first occurrence of
        # each variable head argument. The non-head binders retain source order.
        base = _join(AND, _eq(DECLS, seq, nil), _eq(state, end, start))
        more = _join(AND, _eq(DECLS, seq, cons), ok, _app(r, *params, ds, mid, end))
        return _join(OR, base, _bind('?', [decl, ds, mid] + step_fuel, more))

    actual, possible = _app(run, *args), _app(candidate, *args)
    closure = _all(args, _implies(cases(candidate), possible))
    body = _bind(None, args, _all([candidate], _implies(closure, possible)))
    induction = _all([candidate], _implies(rules(candidate), _all(args, _implies(actual, possible))))
    return ty, body, (rules(run), induction, _all(args, _eq(BOOL, actual, cases(run))))


def _datatype(state, rhs, row, witness):
    """One nonrecursive product, including the duplicate num fields in order."""
    name = sources.SPLIT
    constants = state['constants']
    space = _type('recspace', _nested('prod', *FIELDS))
    expected = {'_mk_' + name: _fun(space, PENDING), '_dest_' + name: _fun(PENDING, space)}
    alias = rhs.get(CONSTRUCTOR)
    require(alias and alias[0] == 'c' and re.fullmatch(r'_[0-9]+', alias[1])
            and constants[CONSTRUCTOR] == alias[2] == _fun(*FIELDS, PENDING)
            and all(constants.get(n) == ty for n, ty in expected.items()),
            'wrong pending constructor or bijections')
    require(rhs.get(alias[1]) == _alpha(types._body(name, 0, FIELDS)), 'wrong pending payload')
    for key, term in zip(row['witnesses'], types._witnesses(name, [(CONSTRUCTOR, FIELDS)]), strict=True):
        witness(key, term)
    return [*expected, alias[1], CONSTRUCTOR]


def names(plan):
    """The auxiliary witness list, interleaved by source registration."""
    groups = plan['expected_inductive_bindings'] + plan['expected_type_bindings']
    tables = {r['unit']: r['witnesses'] for r in groups}
    return [n for r in plan['ordered_sources'] for n in tables.get(r['unit'], [])]


def _claims(old, new, plan, proofs):
    """Validate all non-ordinary definitions and their exact registry positions."""
    sources.check_plan(plan)
    require(list(proofs) == names(plan), 'wrong auxiliary witness sequence')
    prior, current = old['terms']['DEFINITION'], new['terms']['DEFINITION']
    count = len(current) - len(prior)
    require(count >= 0, 'lost primitive definitions')
    _same_terms(prior, current[count:], 'prior definitions changed')
    rhs = types._definitions(current[:count], new['constants'])
    type_rows = audit._extension(old, new, 'type_rows')
    constants = audit._extension(old, new, 'constant_rows')
    require(type_rows == [(r['name'], 0) for r in plan['expected_type_bindings']],
            'wrong pending type registration')

    def witness(key, term):
        raw = _term(proofs[key], new['types'], new['constants'], 0)
        require(raw['alpha'] == _alpha(term), 'changed witness ' + key)

    extra, bijections = {}, set()
    for row in plan['expected_inductive_bindings']:
        ty, body, expected = relation(row['order'])
        name = row['head']
        require(new['constants'].get(name) == ty and rhs.get(name) == _alpha(body),
                'wrong least relation ' + name)
        for key, term in zip(row['witnesses'], expected, strict=True):
            witness(key, term)
        extra[row['unit']] = [name]
    for row in plan['expected_type_bindings']:
        created = _datatype(new, rhs, row, witness)
        extra[row['unit']] = created
        bijections.update(created[:2])

    heads = {d['name']: d['head'] for d in plan['expected_exact_declaration_bindings']}
    order = []
    for row in plan['ordered_sources']:
        # Every auxiliary registration is the first operation of its unit.
        order.extend(extra.get(row['unit'], []))
        order.extend(heads[key] for key in row['declaration_bindings'])
    require(len(order) == len(set(order)) and [n for n, _ in constants] == order[::-1],
            'wrong constant registration sequence')
    require(list(rhs) == [n for n in reversed(order) if n not in bijections],
            'wrong primitive definition sequence')
    return {n for group in extra.values() for n in group}, len(constants), count


def ordinary_view(old, new, plan, proofs):
    """Leave the prior state and the full type and constant lookup maps intact.

    The ordinary checker expects only direct and recursive records here. First
    account for every new registry entry in place. Remove only the checked
    auxiliary rows from its lists. No other bindings or state terms change.
    """
    extra, num_constants, num_defs = _claims(old, new, plan, proofs)
    terms = new['terms']
    ordinary = [r for r in terms['DEFINITION'][:num_defs] if r['alpha'][1][2][1] not in extra]
    constants = [r for r in new['constant_rows'][:num_constants] if r[0] not in extra]
    reduced = dict(new, type_rows=old['type_rows'], constant_rows=constants + old['constant_rows'],
                   terms=dict(terms, DEFINITION=ordinary + old['terms']['DEFINITION']))
    subset = dict(plan, expected_type_bindings=[], expected_type_witnesses=[])
    summary = dict(new_constants=num_constants, new_definitions=num_defs, auxiliaries=sorted(extra),
                   types=[t['name'] for t in plan['expected_type_bindings']],
                   relations=[r['head'] for r in plan['expected_inductive_bindings']])
    return reduced, subset, summary


def take_proofs(records, new, plan, tag):
    """Check the extra block immediately before COMPLETE, including every hidden head."""
    loc = [i for i, row in enumerate(records) if row == [tag + 'COMPLETE']]
    require(len(loc) == 1, 'missing or repeated completion')
    end, = loc
    begin = end - len(names(plan)) - 2 * len(plan['expected_inductive_bindings'])
    require(begin >= 0, 'short witness block')
    pos, proofs = begin, {}
    rules = {r['witnesses'][0]: r for r in plan['expected_inductive_bindings']}
    for name in names(plan):
        if name in rules:
            head = rules[name]['head']
            opened, parsed = records[pos:pos+2]
            require(len(opened) == 4 and opened[:3] == [tag + 'HEAD', name, head]
                    and len(parsed) == 6 and parsed[:4] == [tag + 'RULES', name, '0', '0'],
                    'wrong relation parse event')
            tree = _term(opened[3], new['types'], new['constants'], 1)['alpha']
            closed = knot.recursive_body(tree, head, new['constants'][head])
            require(closed == _term(parsed[4], new['types'], new['constants'], 0)['alpha']
                    == _term(parsed[5], new['types'], new['constants'], 0)['alpha'],
                    'non-reversible relation parse')
            pos += 2
        event = records[pos]
        require(len(event) == 5 and event[:4] == [tag + 'WITNESS', name, '0', '0'],
                'wrong witness event ' + name)
        if name in rules:
            require(event[4] == parsed[5], 'inconsistent registered rules')
        proofs[name] = event[4]
        pos += 1
    return records[:begin] + records[end:], proofs
