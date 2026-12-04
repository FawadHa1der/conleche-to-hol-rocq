"""Pure source-spec model. It reads no Lean artifacts and grants no acceptance.

This is an executable grammar/graph specification over synthetic JSON values,
not a Lean emitter, kernel, proof checker, loader, or native observer.
"""
import copy
import json
import re

NAT = re.compile(r'(?:0|[1-9][0-9]*)\Z', re.ASCII)
INT = re.compile(r'(?:0|-?[1-9][0-9]*)\Z', re.ASCII)
COMMON = {'name': 'Name', 'levelParams': ['Name'], 'type': 'Expr'}
GRAMMAR = {
 'Name': {'anonymous': [], 'str': ['Name', 'String'], 'num': ['Name', 'Nat']},
 'Level': {'zero': [], 'succ': ['Level'], 'max': ['Level', 'Level'],
           'imax': ['Level', 'Level'], 'param': ['Name'], 'mvar': ['Name']},
 'BinderInfo': ['default', 'implicit', 'strictImplicit', 'instImplicit'],
 'Literal': {'natVal': ['Nat'], 'strVal': ['String']},
 'SubstringRaw': {'str': 'String', 'startPos': 'Nat', 'stopPos': 'Nat'},
 'SourceInfo': {'none': [], 'original': ['SubstringRaw', 'Nat', 'SubstringRaw', 'Nat'],
                'synthetic': ['Nat', 'Nat', 'Bool']},
 'Preresolved': {'namespace': ['Name'], 'decl': ['Name', ['String']]},
 'Syntax': {'missing': [], 'node': ['SourceInfo', 'Name', ['Syntax']],
            'atom': ['SourceInfo', 'String'],
            'ident': ['SourceInfo', 'SubstringRaw', 'Name', ['Preresolved']]},
 'DataValue': {'ofString': ['String'], 'ofBool': ['Bool'], 'ofName': ['Name'],
               'ofNat': ['Nat'], 'ofInt': ['Int'], 'ofSyntax': ['Syntax']},
 'KVEntry': {'key': 'Name', 'value': 'DataValue'},
 'MData': ['KVEntry'],
 'Expr': {'bvar': ['Nat'], 'fvar': ['Name'], 'mvar': ['Name'], 'sort': ['Level'],
          'const': ['Name', ['Level']], 'app': ['Expr', 'Expr'],
          'lam': ['Name', 'Expr', 'Expr', 'BinderInfo'],
          'forallE': ['Name', 'Expr', 'Expr', 'BinderInfo'],
          'letE': ['Name', 'Expr', 'Expr', 'Expr', 'Bool'], 'lit': ['Literal'],
          'mdata': ['MData', 'Expr'], 'proj': ['Name', 'Nat', 'Expr']},
 'ReducibilityHints': {'opaque': [], 'abbrev': [], 'regular': ['UInt32']},
 'DefinitionSafety': ['unsafe', 'safe', 'partial'],
 'QuotKind': ['type', 'ctor', 'lift', 'ind'],
 'AxiomVal': {**COMMON, 'isUnsafe': 'Bool'},
 'DefinitionVal': {**COMMON, 'value': 'Expr', 'hints': 'ReducibilityHints',
                   'safety': 'DefinitionSafety', 'all': ['Name']},
 'TheoremVal': {**COMMON, 'value': 'Expr', 'all': ['Name']},
 'OpaqueVal': {**COMMON, 'value': 'Expr', 'isUnsafe': 'Bool', 'all': ['Name']},
 'InductiveVal': {**COMMON, 'numParams': 'Nat', 'numIndices': 'Nat',
                  'all': ['Name'], 'ctors': ['Name'], 'numNested': 'Nat',
                  'isRec': 'Bool', 'isUnsafe': 'Bool', 'isReflexive': 'Bool'},
 'ConstructorVal': {**COMMON, 'induct': 'Name', 'cidx': 'Nat',
                    'numParams': 'Nat', 'numFields': 'Nat', 'isUnsafe': 'Bool'},
 'RecursorRule': {'ctor': 'Name', 'nfields': 'Nat', 'rhs': 'Expr'},
 'RecursorVal': {**COMMON, 'all': ['Name'], 'numParams': 'Nat',
                 'numIndices': 'Nat', 'numMotives': 'Nat', 'numMinors': 'Nat',
                 'rules': ['RecursorRule'], 'k': 'Bool', 'isUnsafe': 'Bool'},
 'QuotVal': {**COMMON, 'kind': 'QuotKind'},
 'ConstantInfo': {'axiomInfo': ['AxiomVal'], 'defnInfo': ['DefinitionVal'],
                  'thmInfo': ['TheoremVal'], 'opaqueInfo': ['OpaqueVal'],
                  'quotInfo': ['QuotVal'], 'inductInfo': ['InductiveVal'],
                  'ctorInfo': ['ConstructorVal'], 'recInfo': ['RecursorVal']},
 'ExternEntry': {'adhoc': ['Name'], 'inline': ['Name', 'String'],
                 'standard': ['Name', 'String'], 'opaque': []},
 'CSimpEntry': {'fromDeclName': 'Name', 'toDeclName': 'Name', 'thmName': 'Name'},
}
RECORDS = set(['SubstringRaw', 'KVEntry', 'AxiomVal', 'DefinitionVal', 'TheoremVal',
              'OpaqueVal', 'InductiveVal', 'ConstructorVal', 'RecursorRule',
              'RecursorVal', 'QuotVal', 'CSimpEntry'])
ENUMS = {'BinderInfo', 'DefinitionSafety', 'QuotKind'}

def fail(message):
    raise ValueError(message)

def validate(kind, value):
    if isinstance(kind, list):
        if type(value) is not list: fail('expected array')
        for item in value: validate(kind[0], item)
        return
    if kind == 'String':
        if type(value) is not str: fail('expected string')
        try: value.encode('utf-8', errors='strict')
        except UnicodeEncodeError: fail('non-scalar string')
        return
    if kind == 'Bool':
        if type(value) is not bool: fail('expected boolean')
        return
    if kind in ('Nat', 'Int', 'UInt32'):
        pattern = INT if kind == 'Int' else NAT
        if type(value) is not str or pattern.fullmatch(value) is None: fail('noncanonical integer')
        if kind == 'UInt32' and int(value) >= 2**32: fail('UInt32 overflow')
        return
    if kind in ENUMS:
        if type(value) is not str or value not in GRAMMAR[kind]: fail('unknown enum')
        return
    shape = GRAMMAR[kind]
    if kind == 'MData':
        validate(shape, value)
    elif kind in RECORDS:
        if type(value) is not dict or set(value) != set(shape): fail('record key mismatch')
        for key, child_kind in shape.items(): validate(child_kind, value[key])
    else:
        if type(value) is not list or not value or type(value[0]) is not str: fail('expected tagged array')
        fields = shape.get(value[0])
        if fields is None or len(value) != len(fields) + 1: fail('constructor/arity mismatch')
        for child_kind, child in zip(fields, value[1:]): validate(child_kind, child)

def canonical(value):
    """Synthetic canonical JSON; real output additionally binds raw UTF-8 bytes."""
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'), allow_nan=False)

def name(*components):
    n = ['anonymous']
    for component in components: n = ['str', n, component]
    return n

def key(n):
    validate('Name', n)
    return canonical(n)

EXPECTED_AXIOMS = [name('propext'), name('Classical', 'choice'), name('Quot', 'sound')]

def check_axioms(rows):
    validate(['Name'], rows)
    keys = [key(n) for n in rows]
    if len(keys) != len(set(keys)): fail('duplicate axiom')
    if set(keys) != {key(n) for n in EXPECTED_AXIOMS}: fail('exact axiom set mismatch')

def children(e):
    tag = e[0]
    if tag == 'app': return [e[1], e[2]]
    if tag in ('lam', 'forallE'): return [e[2], e[3]]
    if tag == 'letE': return [e[2], e[3], e[4]]
    if tag == 'mdata': return [e[2]]
    if tag == 'proj': return [e[3]]
    return []

def level_closed(level, params):
    if level[0] == 'mvar': fail('unresolved universe metavariable')
    if level[0] == 'param' and key(level[1]) not in params: fail('unbound universe')
    if level[0] == 'succ': level_closed(level[1], params)
    if level[0] in ('max', 'imax'):
        level_closed(level[1], params); level_closed(level[2], params)

def closed_expr(e, level_params, depth=0):
    validate('Expr', e)
    params = {key(n) for n in level_params}
    tag = e[0]
    if tag in ('fvar', 'mvar'): fail('open expression')
    if tag == 'bvar' and int(e[1]) >= depth: fail('loose bound variable')
    if tag == 'sort': level_closed(e[1], params)
    if tag == 'const':
        for level in e[2]: level_closed(level, params)
    if tag in ('lam', 'forallE'):
        closed_expr(e[2], level_params, depth); closed_expr(e[3], level_params, depth + 1)
    elif tag == 'letE':
        closed_expr(e[2], level_params, depth); closed_expr(e[3], level_params, depth)
        closed_expr(e[4], level_params, depth + 1)
    else:
        for child in children(e): closed_expr(child, level_params, depth)

def alpha_type(e, level_params):
    """Erase ONLY binder display names; bind universe names by ordered position.

    Metadata is preserved exactly. No reduction, mdata erasure, proof irrelevance,
    constant replacement, or reordering is performed.
    """
    closed_expr(e, level_params)
    pkeys = [key(n) for n in level_params]
    if len(pkeys) != len(set(pkeys)): fail('duplicate universe binder')
    out = copy.deepcopy(e)
    def level(l):
        if l[0] == 'param': return ['universeBinder', str(pkeys.index(key(l[1])))]
        if l[0] == 'succ': return ['succ', level(l[1])]
        if l[0] in ('max', 'imax'): return [l[0], level(l[1]), level(l[2])]
        return copy.deepcopy(l)
    def walk(x):
        if x[0] == 'sort': x[1] = level(x[1])
        if x[0] == 'const': x[2] = [level(l) for l in x[2]]
        if x[0] in ('lam', 'forallE', 'letE'): x[1] = ['anonymous']
        for child in children(x): walk(child)
    walk(out)
    return out

def expr_refs(e):
    """Raw FoldConsts-equivalent references, implemented structurally."""
    validate('Expr', e)
    refs = []
    if e[0] in ('const', 'proj'): refs.append(e[1])
    for child in children(e): refs.extend(expr_refs(child))
    return refs

def strict_graph(constants, roots, expanded=False):
    """Synthetic independent graph. Missing bodies/references fail, never skip.

    expanded adds declaration/recursor references beyond stock CollectAxioms.
    This is graph analysis, not a kernel judgment.
    """
    by_name = {}
    for info in constants:
        validate('ConstantInfo', info)
        tag, val = info
        k = key(val['name'])
        if k in by_name: fail('duplicate constant')
        if len({key(n) for n in val['levelParams']}) != len(val['levelParams']): fail('duplicate universe binder')
        closed_expr(val['type'], val['levelParams'])
        if 'value' in val: closed_expr(val['value'], val['levelParams'])
        by_name[k] = info
    todo = [key(n) for n in roots]; visited = set(); axioms = set(); edges = {}
    while todo:
        k = todo.pop()
        if k in visited: continue
        if k not in by_name: fail('missing referenced constant')
        visited.add(k); tag, val = by_name[k]
        refs = [] if tag == 'quotInfo' and not expanded else expr_refs(val['type'])
        if tag == 'axiomInfo': axioms.add(k)
        if tag in ('defnInfo', 'thmInfo', 'opaqueInfo'): refs += expr_refs(val['value'])
        if tag == 'inductInfo': refs += val['ctors']
        if expanded:
            if 'all' in val: refs += val['all']
            if tag == 'ctorInfo': refs.append(val['induct'])
            if tag == 'recInfo':
                for rule in val['rules']:
                    closed_expr(rule['rhs'], val['levelParams'])
                    refs.append(rule['ctor']); refs += expr_refs(rule['rhs'])
        edges[k] = sorted({key(n) for n in refs})
        todo.extend(edges[k])
    return {'visited': sorted(visited), 'edges': edges, 'axioms': sorted(axioms)}

def verify_alias_application(body, original, universe, arity):
    """Exact lambda/application shape required by this source candidate."""
    validate('Expr', body)
    x = body
    for _ in range(arity):
        if x[0] != 'lam': fail('missing alias binder')
        x = x[3]
    args = []
    while x[0] == 'app': args.append(x[2]); x = x[1]
    args.reverse()
    if x != ['const', original, [['param', universe]]]: fail('wrong alias original/universe')
    if args != [['bvar', str(i)] for i in reversed(range(arity))]: fail('alias argument changed')
    return True

def duplicate_safe_loads(raw):
    def pairs(items):
        out = {}
        for k, v in items:
            if k in out: fail('duplicate JSON key')
            out[k] = v
        return out
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda _: fail('nonfinite JSON'))
