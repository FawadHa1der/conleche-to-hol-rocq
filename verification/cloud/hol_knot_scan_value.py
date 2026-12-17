"""Source model of Scan.scan_value and HOL Light's nested define_type expansion.

The caller pins scan.ml, authenticates both full states and all witness records,
and checks the complete chronological registry around this block. Only fresh
genvar names come from the replay. They can differ between diagnostic and
production. The types, constructor terms and theorem conclusions are rebuilt.
"""
import re

from hol_knot_audit import _extension
from hol_knot_types import _definitions, _variables
from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies,
                                   _join, _nested, _type)
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _same_terms, _term, require


NUM = _type('num')
NUMS = _type('list', NUM)
VALUE = _type('scan_value')
VALUES = _type('list', VALUE)
FIELD = _type('prod', NUM, VALUE)
FIELDS = _type('list', FIELD)
DATA = (NUM, NUMS, BOOL)
PAYLOAD = _nested('prod', *DATA)
SPACE = _type('recspace', PAYLOAD)
AND = '/\\'
WITNESSES = ('Scan.scan_value_INDUCT', 'Scan.scan_value_RECURSION')


def _schema(fields, field, values):
    # define_type_nested unwinds the outer list of fields, then the product,
    # then the list of values. The original six constructors stay first.
    return [(VALUE, 'ScanNat', (NUM,)), (VALUE, 'ScanStr', (NUMS,)),
            (VALUE, 'ScanBool', (BOOL,)), (VALUE, 'ScanList', (values,)),
            (VALUE, 'ScanObject', (fields,)), (VALUE, 'ScanUnit', ()),
            (fields, 'NIL', ()), (fields, 'CONS', (field, fields)),
            (field, ',', (NUM, VALUE)),
            (values, 'NIL', ()), (values, 'CONS', (VALUE, values))]


def _witnesses(order):
    # The induction and recursion statements range over HOL lists and pairs,
    # not the auxiliary types. Each recursive argument supplies an induction
    # premise and a corresponding recursive result to its case function.
    domains = (VALUE, FIELDS, FIELD, VALUES)
    predicates = {ty: ('v', 'p' + str(i), _fun(ty, BOOL)) for i, ty in enumerate(domains)}
    results = {ty: ('var', 'Z' + str(i)) for i, ty in enumerate(order)}
    functions = {ty: ('v', 'g' + str(i), _fun(ty, results[ty])) for i, ty in enumerate(order)}
    cases, operators, equations, conclusions = [], [], [], []
    for tag, (ty, name, fields) in enumerate(_schema(FIELDS, FIELD, VALUES)):
        args = _variables(fields)
        value = _app(('c', name, _fun(*fields, ty)), *args)
        rec = [arg for arg in args if arg[2] in predicates]
        assumptions = [_app(predicates[arg[2]], arg) for arg in rec]
        step = _app(predicates[ty], value)
        cases.append(_all(args, _implies(_join(AND, *assumptions), step) if rec else step))
        rhs = [_app(functions[arg[2]], arg) for arg in rec]
        op = ('v', 'op' + str(tag), _fun(*fields, *(results[arg[2]] for arg in rec), results[ty]))
        operators.append(op)
        equation = _eq(results[ty], _app(functions[ty], value), _app(op, *args, *rhs))
        equations.append(_all(args, equation))
    for ty, predicate in predicates.items():
        x = ('v', 'x', ty)
        conclusions.append(_all([x], _app(predicate, x)))
    induction = _all(list(predicates.values()),
                     _implies(_join(AND, *cases), _join(AND, *conclusions)))
    recursion = _all(operators, _bind('?', list(functions.values()), _join(AND, *equations)))
    return induction, recursion


def _choice(variable, condition):
    ty = variable[2]
    return _app(('c', '@', _fun(_fun(ty, BOOL), ty)), ('l', variable, condition))


def _body(tag, ty, fields):
    # justify_inductive_type_model takes the multiset union of all ordinary
    # field types. Here no constructor has two ordinary fields of one type.
    args = _variables(fields)
    model_args = _variables(t if t in DATA else SPACE for t in fields)
    data = {a[2]: a for a in model_args if a[2] != SPACE}
    slots = [data.get(t, _choice(('v', 'v', t), ('c', 'T', BOOL))) for t in DATA]
    rest = _type('prod', NUMS, BOOL)
    payload = _app(('c', ',', _fun(NUM, rest, PAYLOAD)), slots[0],
                   _app(('c', ',', _fun(NUMS, BOOL, rest)), *slots[1:]))
    numeral = _app(('c', 'NUMERAL', _fun(NUM, NUM)), ('c', '_0', NUM))
    for _ in range(tag):
        numeral = _app(('c', 'SUC', _fun(NUM, NUM)), numeral)
    seq = _fun(NUM, SPACE)
    tail = _bind(None, [('v', 'n', NUM)], ('c', 'BOTTOM', SPACE))
    for a in reversed(model_args):
        if a[2] == SPACE:
            tail = _app(('c', 'FCONS', _fun(SPACE, seq, seq)), a, tail)
    constr = ('c', 'CONSTR', _fun(NUM, PAYLOAD, seq, SPACE))
    model = _bind(None, model_args, _app(constr, numeral, payload, tail))
    # HOL substitutes the model while preserving the lambda application.
    inputs = [a if a[2] in DATA else _app(('c', '_dest_' + a[2][1], _fun(a[2], SPACE)), a)
              for a in args]
    mk = ('c', '_mk_' + ty[1], _fun(SPACE, ty))
    return _bind(None, args, _app(mk, _app(model, *inputs)))


def _iso(src, dst, constructors):
    # The forward map is the choice of the function satisfying exactly the
    # recursion equations of the original HOL pair or list. For a list the
    # head is copied, even when the element type is itself recursive.
    f = ('v', 'f', _fun(src, dst))
    equations = []
    for name, fields, internal in constructors:
        args = _variables(fields)
        left = _app(f, _app(('c', name, _fun(*fields, src)), *args))
        right = _app(internal, *[_app(f, a) if a[2] == src else a for a in args])
        equations.append(_all(args, _eq(dst, left, right)))
    return _choice(f, _join(AND, *equations))


def _model(helpers, names):
    fields, field, values = helpers
    constants, definitions = {}, {}

    def define(name, ty, rhs):
        constants[name] = ty
        definitions[name] = rhs
        return 'c', name, ty

    for ty in sorted([VALUE, *helpers]):
        constants['_mk_' + ty[1]] = _fun(SPACE, ty)
        constants['_dest_' + ty[1]] = _fun(ty, SPACE)
    base = []
    for i, (ty, _, args) in enumerate(_schema(*helpers)):
        base.append(define(names[i], _fun(*args, ty), _body(i, ty, args)))
    # define_type_nested lifts these constructors back through the three
    # isomorphisms, in reverse unwinding order, then defines the aliases.
    to_values = _iso(VALUES, values, [('NIL', (), base[9]), ('CONS', (VALUE, VALUES), base[10])])
    xs = ('v', 'xs', VALUES)
    public_list = define(names[11], _fun(VALUES, VALUE),
                         _bind(None, [xs], _app(base[3], _app(to_values, xs))))
    to_field = _iso(FIELD, field, [(',', (NUM, VALUE), base[8])])
    h, t = ('v', 'h', FIELD), ('v', 't', fields)
    cons = define(names[12], _fun(FIELD, fields, fields),
                  _bind(None, [h, t], _app(base[7], _app(to_field, h), t)))
    to_fields = _iso(FIELDS, fields, [('NIL', (), base[6]), ('CONS', (FIELD, FIELDS), cons)])
    xs = ('v', 'xs', FIELDS)
    public_object = define(names[13], _fun(FIELDS, VALUE),
                           _bind(None, [xs], _app(base[4], _app(to_fields, xs))))
    public = [*base[:3], public_list, public_object, base[5]]
    for (_, name, args), c in zip(_schema(FIELDS, FIELD, VALUES)[:6], public, strict=True):
        define(name, _fun(*args, VALUE), c)
    return constants, definitions


def verify_scan_value(before, after, proofs):
    """Return the exact chronological type, constant and definition names."""
    types = _extension(before, after, 'type_rows')[::-1]
    constants = _extension(before, after, 'constant_rows')[::-1]
    old = before['terms']['DEFINITION']
    new = after['terms']['DEFINITION']
    n = len(new) - len(old)
    require(n >= 20, 'missing nested primitives')
    _same_terms(old, new[n:], 'changed prior primitives')
    rows = new[:n][::-1]
    # The helper types and constructors are contiguous. Use public anchors
    # so surrounding types and ordinary declarations are checked separately.
    i = types.index(('scan_value', 0))
    require(i >= 3, 'missing nested types')
    new_types = types[i-3:i+1]
    require(all(arity == 0 for _, arity in new_types), 'wrong nested arity')
    nested = [n for n, _ in new_types[:-1]]
    require(all(re.fullmatch(r'(list|prod)_[1-9][0-9]*', n) for n in nested),
            'invalid auxiliary type names')
    index = min(int(t.split('_')[1]) for t in nested)
    helper_names = [f'list_{index}', f'prod_{index + 1}', f'list_{index + 2}']
    require(nested == sorted(helper_names), 'wrong auxiliary type order')
    heads = [n for n, _ in constants]
    j = heads.index('ScanNat')
    require(j >= 22, 'missing constructor definitions')
    generated = heads[j-14:j]
    require(all(re.fullmatch(r'_[1-9][0-9]*', n) for n in generated),
            'invalid generated constructor names')
    ids = [int(n[1:]) for n in generated]
    require(ids[:11] == list(range(index + 3, index + 14))
            and ids[10] < ids[11] < ids[12] < ids[13], 'wrong generated constructor order')
    expected, bodies = _model(list(map(_type, helper_names)), generated)
    require(constants[j-22:j+6] == list(expected.items()), 'wrong nested constructor registrations')
    definitions = _definitions(rows, after['constants'])
    k = list(definitions).index('ScanNat')
    require(k >= 14 and list(definitions)[k-14:k+6] == list(bodies),
            'wrong nested primitive order')
    for name, rhs in bodies.items():
        require(definitions[name] == _alpha(rhs), 'wrong nested constructor body ' + name)
    public = dict(zip(helper_names, [FIELDS, FIELD, VALUES], strict=True))
    order = [public[t] for t in nested] + [VALUE]
    for key, tree in zip(WITNESSES, _witnesses(order), strict=True):
        actual = _term(proofs[key], after['types'], after['constants'], 0)
        require(actual['alpha'] == _alpha(tree), 'wrong nested witness ' + key)
    return [n for n, _ in new_types], list(expected), list(bodies)
