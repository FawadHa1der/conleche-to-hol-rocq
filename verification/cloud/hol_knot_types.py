"""Independent checks for the nonrecursive HOL datatypes in knot rows 65–567.

The source determines the typed models and the standard define_type witnesses.
Only generated constructor names are recovered from the runtime. The caller
authenticates the log, checks hypothesis counts and compares the prior state.
"""
import hashlib
import re

from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies,
                                   _join, _nested, _type)
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require


NUM = _type('num')


def _schemas():
    # Each digest pins the complete contents of the corresponding define_type
    # string. The field types here are independent of the runtime registry.
    expr, state = _type('kexpr'), _type('source_cached_state')
    err, name = _type('source_error'), _type('kname')
    info, table = _type('constant_info'), _type('source_proj_table')
    answer = _type('sum', err, _type('prod', expr, state))
    verdict = _type('sum', err, _type('prod', BOOL, state))
    unary = _fun(NUM, expr, state, answer)
    binary = _fun(NUM, expr, expr, state, verdict)
    calls = (_fun(BOOL, unary), unary, unary, binary, binary, unary)
    base = (_fun(name, _type('option', _nested('prod', NUM, NUM, NUM))),
            _type('list', _type('prod', _type('list', info), _type('list', table))), NUM)
    indexed = (_type('source_full_env'), _fun(name, _type('option', _type('prod', NUM, info))),
               NUM, _type('source_frozen_base'), _type('list', info),
               _fun(name, _type('option', table)))
    # Row 534. V is a registered arity-zero type from checker_foundation.ml.
    value, names, exprs = _type('V'), _type('list', name), _type('list', expr)
    nat_names, values = _fun(name, NUM), _fun(NUM, value)
    group = _fun(NUM, _type('list', exprs))
    datum = (names, names, NUM, _type('klevel'), exprs, _fun(NUM, exprs), _fun(NUM, exprs),
             _fun(nat_names, NUM, NUM), group, group, _fun(NUM, names), _type('kenv'),
             _fun(name, nat_names, value), _fun(nat_names, values, values, NUM, value),
             _fun(nat_names, NUM, NUM, _type('list', value), value))
    return {
        'source_memo_lane': (
            70, 'Source_cached_memo_lanes',
            '68452b3d2ad732dc615fe00235e75881fadd1593231f9a4080fc112eaaa44263',
            [('SourceMemoCore', (BOOL,)), ('SourceMemoWhnf', ()),
             ('SourceMemoInfer', ()), ('SourceMemoIO', ())]),
        'source_cached_calls': (
            71, 'Source_cached_calls',
            '81a3127598cdf0492561eaf2e62714dbfdeb08f68ffd05c77244c4672c290d33',
            [('SourceCachedCalls', calls)]),
        'source_frozen_base': (
            74, 'Source_indexed_env',
            'db0fc8f1d0357fef55bc53c58614e816169b19875d0a0b7093f9e36c80c10dc9',
            [('SourceFrozenBase', base)]),
        'source_indexed_env': (
            74, 'Source_indexed_env',
            'ad5f310a08db8e921b192cdb67eb703f2f8f8482a76f32d7195b583db31858b1',
            [('SourceIndexedEnv', indexed)]),
        'source_cached_whnf_step': (
            112, 'Source_cached_beta_peel',
            '65871292406677f14509ed4fe46bf07725fb956d98a2ab10703a620f6dc94a1a',
            [('SourceCachedWhnfDone', (expr,)), ('SourceCachedWhnfContinue', (expr,))]),
        'source_split_kind': (
            142, 'Source_split_checks',
            '4b36a3db8ca83835990423d8445c91adcc99e9cc952d4b5633c445ed9990a7e0',
            [('SourceSplitDefn', ()), ('SourceSplitThm', ()), ('SourceSplitOpaque', ())]),
        'source_split_group': (
            142, 'Source_split_checks',
            'b5b6da1a1924315522c8ed601aee4f18b60e2ba15f3ed04c866b680901e24d5e',
            [('SourceSplitGroup', (_type('source_split_kind'), _type('constant_val'), expr))]),
        'source_lfp_datum': (
            534, 'Source_stored_lfp_data',
            'f10c137a3cba89da0eecdc5c2059d64cb68d8d8ea46645b49b0e9d345dbe09e8',
            [('SourceLfpDatum', datum)]),
    }


def _variables(fields):
    return [('v', 'arg' + str(i), field) for i, field in enumerate(fields)]


def _witnesses(name, constructors):
    # define_type uses one case per constructor and the same result type Z
    # across the equations of the recursion theorem for one nonmutual type.
    ty, z = _type(name), ('var', 'Z')
    p, x = ('v', 'P', _fun(ty, BOOL)), ('v', 'x', ty)
    g = ('v', 'g', _fun(ty, z))
    cases, functions, equations = [], [], []
    for constructor, fields in constructors:
        args = _variables(fields)
        value = _app(('c', constructor, _fun(*fields, ty)), *args)
        f = ('v', 'f_' + constructor, _fun(*fields, z))
        functions.append(f)
        cases.append(_all(args, _app(p, value)))
        equations.append(_all(args, _eq(z, _app(g, value), _app(f, *args))))
    induction = _all([p], _implies(_join('/\\', *cases), _all([x], _app(p, x))))
    recursion = _all(functions, _bind('?', [g], _join('/\\', *equations)))
    return induction, recursion


def _body(name, tag, fields):
    # HOL Light's justify_inductive_type_model packs nonrecursive arguments
    # in a right-associated product. Nullary constructors of source_memo_lane
    # and source_split_kind both use the default choice @v:bool. T.
    args = _variables(fields)
    if fields:
        payload = args[-1]
        ty = fields[-1]
        for arg in reversed(args[:-1]):
            pair = _type('prod', arg[2], ty)
            payload = _app(('c', ',', _fun(arg[2], ty, pair)), arg, payload)
            ty = pair
    else:
        ty = BOOL
        payload = _bind('@', [('v', 'v', BOOL)], ('c', 'T', BOOL))
    numeral = _app(('c', 'NUMERAL', _fun(NUM, NUM)), ('c', '_0', NUM))
    for _ in range(tag):
        numeral = _app(('c', 'SUC', _fun(NUM, NUM)), numeral)
    space = _type('recspace', ty)
    tail = _bind(None, [('v', 'n', NUM)], ('c', 'BOTTOM', space))
    constr = ('c', 'CONSTR', _fun(NUM, ty, _fun(NUM, space), space))
    model = _bind(None, args, _app(constr, numeral, payload, tail))
    # define_inductive_type_constructor substitutes the model under the
    # abstraction without reducing the resulting lambda application.
    mk = ('c', '_mk_' + name, _fun(space, _type(name)))
    return _bind(None, args, _app(mk, _app(model, *args)))


def _definitions(primitive_definition_rows, constants):
    rhs = {}
    for row in primitive_definition_rows:
        tree = row['alpha']
        require(row['free_variables'] == 0 and tree[0] == tree[1][0] == 'a'
                and tree[1][1][:2] == ('c', '=') and tree[1][2][0] == 'c',
                'expected a closed primitive equation')
        _, head, ty = tree[1][2]
        require(head not in rhs and ty == constants[head],
                'repeated or specialized primitive definition ' + head)
        rhs[head] = tree[2]
    return rhs


def check_types(plan, state, primitive_definition_rows, named_witnesses):
    """Check all new type registrations and return their constant names.

    state is validate_full_state(terminal), rows carry decoded alpha trees,
    and named_witnesses maps qualified witness names to raw conclusion hex.
    """
    constants = state['constants']
    rhs = _definitions(primitive_definition_rows, constants)
    specs = {name: spec for name, spec in _schemas().items()
             if plan['first'] <= spec[0] <= plan['last']}
    rows = plan['expected_type_bindings']
    require([r['name'] for r in rows] == list(specs), 'missing or unsupported type binding')
    links, expected, bijections = {}, {}, {}
    for row in rows:
        name = row['name']
        _, unit, digest, constructors = specs[name]
        require(row['unit'] == unit and row['arity'] == state['types'][name] == 0
                and hashlib.sha256(row['quotation'].encode()).hexdigest()
                == row['quotation_sha256'] == digest, 'changed type declaration ' + name)
        require([(c['name'], c['tag'], c['arity']) for c in row['constructors']] ==
                [(c, i, len(fields)) for i, (c, fields) in enumerate(constructors)],
                'changed constructor sequence ' + name)
        clauses = [' '.join([c['name'], *c['fields']]) for c in row['constructors']]
        require(name + ' = ' + ' | '.join(clauses) == ' '.join(row['quotation'].split()),
                'constructor fields do not match source ' + name)
        names = [unit + '.' + name + suffix for suffix in ('_INDUCT', '_RECURSION')]
        require(row['witnesses'] == names, 'wrong witness binding ' + name)
        expected.update(zip(names, _witnesses(name, constructors), strict=True))
        # HOL takes the multiset union of the constructors' field types.
        # All nonempty field lists within each supported type coincide.
        # The entirely nullary source_split_kind uses the bool fallback.
        fields = constructors[0][1]
        payload = _nested('prod', *fields) if fields else BOOL
        require(all(fs == fields or (not fs and payload == BOOL) for _, fs in constructors),
                'unsupported constructor payload ' + name)
        space, ty = _type('recspace', payload), _type(name)
        bijections['_mk_' + name] = _fun(space, ty)
        bijections['_dest_' + name] = _fun(ty, space)
        for tag, (constructor, fields) in enumerate(constructors):
            alias = rhs[constructor]
            require(alias[0] == 'c' and re.fullmatch(r'_[0-9]+', alias[1])
                    and alias[2] == constants[constructor] == _fun(*fields, ty),
                    'incorrect constructor alias ' + constructor)
            require(alias[1] not in links.values() and
                    rhs.get(alias[1]) == _alpha(_body(name, tag, fields)),
                    'wrong primitive constructor body ' + constructor)
            links[constructor] = alias[1]
    require(all(constants.get(k) == v for k, v in bijections.items()),
            'wrong abstraction or representation type')
    heads = {r['head'] for r in plan['expected_exact_declaration_bindings']}
    require(set(rhs) == heads | set(links) | set(links.values()), 'unaccounted primitive definition')
    require(plan['expected_type_witnesses'] == list(expected) and
            set(named_witnesses) == set(expected), 'missing or extra datatype witness')
    for key, term in expected.items():
        actual = _term(named_witnesses[key], state['types'], constants, 0)
        require(actual['alpha'] == _alpha(term), 'unexpected datatype theorem ' + key)
    return {'new_types': dict.fromkeys(specs, 0), 'constructor_links': links,
            'bijections': sorted(bijections), 'witnesses': list(expected)}

