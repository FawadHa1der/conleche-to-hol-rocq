"""Independent typed syntax for Source_actual_cached_committed_trace.

The inputs below are source types. No observed type, definition, term or
witness supplies an expected formula. The normalized form expands only the
successful GoodB conjunct by SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS. That
form is for the separate diagnostic and must be audited as a distinct
kernel registration. The original schemas remain polymorphic.
"""
import re

from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _implies, _join, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require

NUM, EXPR, NAME, MODE, ERROR = map(_type,('num','kexpr','kname','source_mode','source_error'))
DECL = _type('kdeclaration')
DECLS = _type('list', DECL)
PENDING = _type('source_split_pending')
INDEXED = _nested('prod',NUM,_type('source_indexed_env'),_type('list',PENDING))
PIN = _nested('prod', EXPR, _type('list',EXPR), _type('list',_type('prod',NAME,EXPR)))
PINS = _type('list',_nested('prod', _type('list',NUM), *([PIN]*8)))
AND, OR = '/\\', '\\/'


def generated(tree):
    """Collect generated type variables by first occurrence, ignoring ordinary names."""
    result = {}
    stack = [tree]
    while stack:
        node = stack.pop()
        if not isinstance(node,tuple):
            continue
        if node[:1] == ('var',):
            if node[1].startswith('?'):
                require(re.fullmatch(r'\?[0-9]+',node[1]), 'malformed generated type')
                result[node[1]] = None
        else:
            stack.extend(reversed(node))
    return list(result)


def substitute(tree, mapping):
    if not isinstance(tree,tuple):
        return tree
    if tree[:1] == ('var',) and tree[1].startswith('?'):
        require(tree[1] in mapping, 'unexpected generated variable')
        return ('var',mapping[tree[1]])
    return tuple(substitute(child,mapping) for child in tree)


HEAD = 'source_actualCachedCommitted'
WORKER = 'source_actualCachedWorkerInstall'
GOOD = 'source_actualCachedGoodB'
CS = _type('list', _type('constant_info'))
TABLES = _type('list', _type('source_proj_table'))
SLOT = _type('prod', CS, TABLES)
SLOTS = _type('list', SLOT)
GROUP = _type('option', _type('source_split_group'))
FE = _type('source_indexed_env')
PEND = _type('list', PENDING)
BASE = _fun(_type('kname'), _type('option', _nested('prod', NUM, NUM, NUM)))
VIS = _type('list', NUM)
CONFIG = (NUM, MODE, _fun(EXPR, BOOL), _fun(EXPR, NUM, NUM), PINS)
TABLE = (DECLS, BASE, SLOTS, VIS)
HEAD_TYPE = _fun(*CONFIG, *TABLE, NUM, NUM, INDEXED, INDEXED, BOOL)
OUTPUT = _nested('prod', CS, TABLES, GROUP)
RESULT = _type('sum', ERROR, OUTPUT)
WORKER_TYPE = _fun(*CONFIG, FE, DECL, RESULT)
# Independent variables. An error parameter hidden by an INR and ignored by
# the match has no type equation with the separately parsed worker result.
ERR_VAR, GROUP_VAR = ('var', '?0'), ('var', '?1')


def good_type(error, group):
    return _fun(*TABLE, NUM, _type('sum', error, _nested('prod', CS, TABLES, group)), BOOL)


def match_schema(value, expected):
    """Allow exactly a bijection of parser-generated type names."""
    src, dst = generated(expected), generated(value)
    require(len(src) == len(dst) and substitute(expected, dict(zip(src, dst, strict=True))) == value
            and substitute(value, dict(zip(dst, src, strict=True))) == expected,
            'changed typed statement, type schema, or identification of generated variables')


def _triple(x, y, z):
    pair = _type('prod', y[2], z[2])
    return _app(('c', ',', _fun(x[2], pair, _type('prod', x[2], pair))), x,
                _app(('c', ',', _fun(y[2], z[2], pair)), y, z))


def _inr(error, x, y, z):
    ty = _nested('prod', x[2], y[2], z[2])
    return _app(('c', 'INR', _fun(ty, _type('sum', error, ty))), _triple(x, y, z))


def _con(name, ty, *args):
    return _app(('c', name, ty), *args)


def model():
    params = [('v', name, ty) for name, ty in zip(
        'fuel mode exclusive key pins ds B slots vis'.split(), CONFIG + TABLE, strict=True)]
    config, table = params[:5], params[5:]
    ds, base, slots, vis = table
    seq, n, k, i = [('v', name, NUM) for name in ('seq', 'n', 'k', 'i')]
    start, end = [('v', name, INDEXED) for name in ('start', 'out')]
    fe, pending = ('v', 'fe', FE), ('v', 'pending', PEND)
    cs, q, group = ('v', 'cs', CS), ('v', 'Q', TABLES), ('v', 'group', GROUP)
    raw_group = ('v', 'group', GROUP_VAR)
    run, candidate = ('c', HEAD, HEAD_TYPE), ('v', 'R', HEAD_TYPE)
    zero = _con('NUMERAL', _fun(NUM, NUM), ('c', '_0', NUM))
    suc = lambda x: _con('SUC', _fun(NUM, NUM), x)
    at = lambda xs: _con('EL', _fun(NUM, xs[2], xs[2][2][0]), k, xs)
    below = lambda xs: _con('<', _fun(NUM, NUM, BOOL), k, _con('LENGTH', _fun(xs[2], NUM), xs))
    good = lambda g: _con(GOOD, good_type(ERR_VAR, g[2]), *table, k, _inr(ERR_VAR, cs, q, g))
    checked = _join(AND, below(ds), below(vis), _con('source_andPinOk', _fun(DECL, BOOL), at(ds)),
                    _con('source_frozenCommitOK', _fun(BASE, SLOTS, NUM, CS, TABLES, BOOL),
                         base, slots, at(vis), cs, q))
    guards = [below(ds), below(vis), _eq(NUM, at(vis), _con('source_indexedVisible', _fun(FE, NUM), fe))]
    view = _con('source_indexedWorkerView', _fun(BASE, SLOTS, NUM, FE), base, slots, at(vis))
    worked = _eq(RESULT, _con(WORKER, WORKER_TYPE, *config, view, at(ds)), _inr(ERROR, cs, q, group))
    delta = _con('source_indexedDelta', _fun(FE, CS, TABLES, FE), fe, cs, q)
    pushed = _con('source_indexedPushPending', _fun(PEND, NUM, NUM, GROUP, PEND),
                  pending, i, at(vis), group)
    before = _triple(i, fe, pending)
    pair = _type('prod', FE, PEND)
    after = _con(',', _fun(NUM, pair, INDEXED), suc(i), _con(',', _fun(FE, PEND, pair), delta, pushed))
    recur = lambda r: _app(r, *params, n, suc(k), after, end)
    args = params + [seq, k, start, end]
    actual, possible = _app(run, *args), _app(candidate, *args)
    tail = [i, fe, pending]
    found = [cs, q, group]
    head = _app(run, *params, suc(n), k, before, end)

    def rules(r, success):
        base_rule = _all(params + [k] + tail, _app(r, *params, zero, k, before, before))
        step = _implies(_join(AND, *guards, worked, success, recur(r)),
                        _app(r, *params, suc(n), k, before, end))
        return _join(AND, base_rule, _all(params + [n, k] + tail + found + [end], step))

    def cases(r, success):
        # ind_defs.ml: variables appearing as head arguments are replaced
        # by their first formal parameters. Neither tuple is a variable.
        # The remaining variables are existential in source binder order.
        nil = _join(AND, _eq(NUM, seq, zero), _eq(INDEXED, start, before), _eq(INDEXED, end, before))
        more = _join(AND, _eq(NUM, seq, suc(n)), _eq(INDEXED, start, before),
                     *guards, worked, success, recur(r))
        return _join(OR, _bind('?', tail, nil), _bind('?', [n] + tail + found, more))

    def form(success):
        closure = _all(args, _implies(cases(candidate, success), possible))
        body = _bind(None, args, _all([candidate], _implies(closure, possible)))
        step = _implies(rules(candidate, success), _all(args, _implies(actual, possible)))
        triples = (rules(run, success), _all([candidate], step), _all(args, _eq(BOOL, actual, cases(run, success))))
        return body, triples

    success = good(group)
    original = form(success)
    normalized = form(checked)
    relation_eq = _all([candidate], _eq(BOOL, rules(candidate, success), rules(candidate, checked)))
    good_success = _all(table + [k, cs, q, raw_group], _eq(BOOL, good(raw_group), checked))
    zero_clause = _all(params + [k, start, end], _eq(BOOL,
                       _app(run, *params, zero, k, start, end), _eq(INDEXED, end, start)))
    successor_clause = _all(params + [n, k] + tail + [end], _eq(BOOL, head,
                       _join(AND, *guards, _bind('?', found, _join(AND, worked, success, recur(run))))))
    return original, normalized, relation_eq, (good_success, zero_clause, successor_clause)


def check_term(state, encoded, expected):
    actual = _term(encoded, state['types'], state['constants'], 0)['alpha']
    match_schema(actual, _alpha(expected))


def check_types(state):
    constants = state['constants']
    require(constants[WORKER] == WORKER_TYPE and constants[HEAD] == HEAD_TYPE,
            'different worker signature or committed relation arity')
    match_schema(constants[GOOD], good_type(ERR_VAR, GROUP_VAR))


def check_registered(state, rhs, encoded, *, normalized):
    """Validate actual primitive definition and the corresponding three witnesses.

    Reject a free type parameter hidden in the observed primitive body.
    Validating the diagnostic also requires check_surface and check_bridge.
    """
    original, expanded, _, _ = model()
    check_types(state)
    body, witnesses = expanded if normalized else original
    require(set(generated(rhs[HEAD])) <= set(generated(state['constants'][HEAD])),
            'unreflected type variable in source_actualCachedCommitted definition')
    match_schema(rhs[HEAD], _alpha(body))
    for raw, witness in zip(encoded, witnesses, strict=True):
        check_term(state, raw, witness)


def check_surface(state, encoded):
    """Require each exact original quotation, including polymorphic types."""
    _, _, _, expected = model()
    for raw, statement in zip(encoded, expected, strict=True):
        check_term(state, raw, statement)


def check_bridge(state, original_triple, encoded_equivalence):
    """A derivation of normalized witnesses alone does not discharge this."""
    (_, witnesses), _, eq, _ = model()
    for raw, witness in zip(original_triple, witnesses, strict=True):
        check_term(state, raw, witness)
    check_term(state, encoded_equivalence, eq)


# Exact standalone signature. These ten abstract datatypes and seven
# operations deliberately have no introduction, equation or rewrite rules.
ABSTRACT = ('kexpr','kname','source_mode','source_error','kdeclaration','source_split_pending',
            'source_indexed_env','constant_info','source_proj_table','source_split_group')
OPERATIONS = {
    'source_andPinOk': _fun(DECL,BOOL),
    'source_frozenCommitOK': _fun(BASE,SLOTS,NUM,CS,TABLES,BOOL),
    'source_indexedVisible': _fun(FE,NUM),
    WORKER: WORKER_TYPE,
    'source_indexedWorkerView': _fun(BASE,SLOTS,NUM,FE),
    'source_indexedDelta': _fun(FE,CS,TABLES,FE),
    'source_indexedPushPending': _fun(PEND,NUM,NUM,GROUP,PEND),
}
