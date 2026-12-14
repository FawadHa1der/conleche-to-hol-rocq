"""Compare the stage 2 inductive witnesses with their source specifications.

Build typed syntax in the audit decoder's format and compare modulo bound
variable names. Neither the witnesses nor the registered types supply the
expected propositions.
"""
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require


def _type(name, *args):
    return ('con', name, args)


def _nested(name, *types):
    result = types[-1]
    for field in reversed(types[:-1]):
        result = _type(name, field, result)
    return result


def _fun(*types):
    return _nested('fun', *types)


def _app(head, *args):
    for arg in args:
        head = ('a', head, arg)
    return head


def _bind(symbol, variables, body):
    for var in reversed(variables):
        body = ('l', var, body)
        if symbol:
            body = _app(('c', symbol, _fun(_fun(var[2], BOOL), BOOL)), body)
    return body


def _all(variables, body):
    return _bind('!', variables, body)


def _eq(ty, left, right):
    return _app(('c', '=', _fun(ty, ty, BOOL)), left, right)


def _implies(left, right):
    return _app(('c', '==>', _fun(BOOL, BOOL, BOOL)), left, right)


def _join(symbol, *clauses):
    result = clauses[-1]
    for clause in reversed(clauses[:-1]):
        result = _app(('c', symbol, _fun(BOOL, BOOL, BOOL)), clause, result)
    return result


def _datatype_witnesses():
    # source_cached_control.ml and source_major_branches.ml. The three
    # datatypes have no recursive fields. HOL's define_type therefore gives
    # one premise and one recursion equation per constructor.
    expr, name, level = map(_type, ('kexpr', 'kname', 'klevel'))
    expr_opt, bool_opt = _type('option', expr), _type('option', BOOL)
    modes = _type('source_mode_memos')
    levels = _type('list', level)
    lookup = _fun(_type('prod', name, levels), expr_opt)
    memo_fields = (_fun(expr, expr_opt),) * 5 + (_fun(_type('prod', expr, expr), bool_opt),)
    state_fields = (lookup, lookup, _fun(_nested('prod', name, name, levels), expr_opt),
                    modes, _fun(level, _type('option', level)), _fun(level, bool_opt),
                    _fun(_type('prod', level, level), bool_opt),
                    _fun(_nested('prod', expr, _type('list', expr), _type('num')), expr_opt),
                    modes)
    specs = {
        'Source_cached_control.source_mode_memos': [('SourceModeMemos', memo_fields)],
        'Source_cached_control.source_cached_state': [('SourceCachedState', state_fields)],
        'Source_major_branches.source_major_branch': [
            ('SourceMajorK', ()), ('SourceMajorEta', ()), ('SourceMajorAnd', ())],
    }
    result = {}
    # create_recursive_functions uses Z as the common result type.
    z = ('var', 'Z')
    for key, constructors in specs.items():
        ty = _type(key.split('.')[1])
        p, x = ('v', 'P', _fun(ty, BOOL)), ('v', 'x', ty)
        g = ('v', 'g', _fun(ty, z))
        cases, functions, equations = [], [], []
        for constructor, fields in constructors:
            args = [('v', str(i), field) for i, field in enumerate(fields)]
            value = _app(('c', constructor, _fun(*fields, ty)), *args)
            f = ('v', 'f_' + constructor, _fun(*fields, z))
            cases.append(_all(args, _app(p, value)))
            functions.append(f)
            equations.append(_all(args, _eq(z, _app(g, value), _app(f, *args))))
        result[key + '_INDUCT'] = _all([p], _implies(_join('/\\', *cases), _all([x], _app(p, x))))
        result[key + '_RECURSION'] = _all(functions, _bind('?', [g], _join('/\\', *equations)))
    return result


def _hoist():
    # The three source_hRun clauses in source_hoist_walk.ml.
    num = _type('num')
    slot = _type('option', num)
    target, stack = _type('list', slot), _type('list', num)
    edge = _fun(num, stack)
    relation = _fun(num, edge, target, stack, target, BOOL)
    run, r = ('c', 'source_hRun', relation), ('v', 'R', relation)
    i, e, t = ('v', 'i', num), ('v', 'edges', edge), ('v', 'target', target)
    s, f = ('v', 'stack', stack), ('v', 'final', target)
    k, rest = ('v', 'k', num), ('v', 'rest', stack)
    args = [i, e, t, s, f]
    nil = ('c', 'NIL', stack)
    cons = _app(('c', 'CONS', _fun(num, stack, stack)), k, rest)
    at = _app(('c', 'source_hAt', _fun(target, num, slot)), t, k)
    pending = _app(('c', 'source_hPending', _fun(num, slot, BOOL)), i, at)
    seen = _app(('c', '~', _fun(BOOL, BOOL)), pending)
    marked = _app(('c', 'source_hMark', _fun(target, num, num, target)), t, k, i)
    reversed_edges = _app(('c', 'REVERSE', _fun(stack, stack)), _app(e, k))
    pushed = _app(('c', 'APPEND', _fun(stack, stack, stack)), reversed_edges, rest)

    def steps(rel):
        return (_join('/\\', seen, _app(rel, i, e, t, rest, f)),
                _join('/\\', pending, _app(rel, i, e, marked, pushed, f)))

    def rules(rel):
        return _join('/\\', _all([i, e, t], _app(rel, i, e, t, nil, t)),
                     *(_all([i, e, t, k, rest, f], _implies(step, _app(rel, i, e, t, cons, f)))
                       for step in steps(rel)))

    # HOL's canonicalize_clauses unifies the head arguments with five
    # variables. Repeated targets and stack patterns become equalities.
    def cases(rel):
        return _join('\\/', _join('/\\', _eq(stack, s, nil), _eq(target, f, t)),
                     *(_bind('?', [k, rest], _join('/\\', _eq(stack, s, cons), step))
                       for step in steps(rel)))

    # derive_canon_inductive_relations defines the least closed relation.
    actual, candidate = _app(run, *args), _app(r, *args)
    closure = _all(args, _implies(cases(r), candidate))
    body = _bind(None, args, _all([r], _implies(closure, candidate)))
    return body, {
        'Source_hoist_walk.SOURCE_H_RUN_RULES': rules(run),
        'Source_hoist_walk.SOURCE_H_RUN_INDUCT':
            _all([r], _implies(rules(r), _all(args, _implies(actual, candidate)))),
        'Source_hoist_walk.SOURCE_H_RUN_CASES': _all(args, _eq(BOOL, actual, cases(run))),
    }


def check_inductives(rhs, state, audit):
    """Check the least-relation body and all nine non-declaration witnesses."""
    body, expected = _hoist()
    require(rhs.get('source_hRun') == _alpha(body), 'source_hRun definition differs from closure')
    expected.update(_datatype_witnesses())
    rows = [row for row in audit['registration_witnesses'] if row['name'] in expected]
    require(len(rows) == 9 and {row['name'] for row in rows} == set(expected),
            'missing or duplicate stage 2 inductive witness')
    for row in rows:
        actual = _term(row['hex'], state['types'], state['constants'], 0)
        require(actual['alpha'] == _alpha(expected[row['name']]),
                'unexpected inductive witness ' + row['name'])
