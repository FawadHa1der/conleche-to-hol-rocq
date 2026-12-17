"""Audit datatype equations and both closed witnesses for Scan and Export_c.

The caller authenticates every source byte and the complete two kernel
states. The nested scan_value compiler is checked in hol_knot_scan_value.
This module never reads files, executes proofs, or supplies acceptance.
"""
from hashlib import sha256
import re

from hol_knot_audit import _extension
from hol_knot_types import _definitions, _variables
from hol_stage2_inductives import (_all, _app, _bind, _eq, _fun, _implies,
                                   _join, _nested, _type)
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, _same_terms, require


A, B, Z = [('var', n) for n in 'ABZ']
NUM = _type('num')
BYTES = _type('list', NUM)
VALUE = _type('scan_value')
RESULT = _type('scan_result', A)
STEP = _type('scan_step', A, B)
# Every type string is pinned. Model the public domain types independently.
SCHEMAS = {
    'scan_result': (
        'Scan', '96a75707390fd4ce79359bd674a0eb2b25256e4ae07e60f7e5e9ac1c1ab84421', RESULT,
        [('ScanOK', (A, BYTES)), ('ScanError', (NUM, BYTES))]),
    'scan_step': (
        'Scan', '5063cb9eef1c5afcfdcc58aa1e65edae32fa961e83c40102ef81dff274a3c2a6', STEP,
        [('ScanDone', (RESULT,)), ('ScanMore', (BYTES, B))]),
    'scan_value': (
        'Scan', '4e454cdaa4748f4e9b6dcf8af374e22ea9bc6d1f0ece763ff41d9a1c7985053e', VALUE,
        [('ScanNat', (NUM,)), ('ScanStr', (BYTES,)), ('ScanBool', (BOOL,)),
         ('ScanList', (_type('list', VALUE),)),
         ('ScanObject', (_type('list', _type('prod', NUM, VALUE)),)), ('ScanUnit', ())]),
    'full_line': (
        'Scan', '95620501020fe0841fdae8ac4f4206df7391f0794f852d61e7274fc3ba8cbb72', _type('full_line'),
        [('FullIndexed', (NUM, NUM, NUM, VALUE)), ('FullDeclaration', (NUM, VALUE)),
         ('FullHeader', ()), ('FullBlank', ())]),
    'full_failure': (
        'Export_c', '6d7e8846e0da85807e93835af85afbce1837724d72647dddd008fb58c4912621', _type('full_failure'),
        [('FullUndefined', (NUM, NUM)), ('FullRebound', (NUM, NUM)), ('FullInvalid', (NUM,)),
         ('FullDeclined', (NUM,)), ('FullUnknownQuot', (BYTES,)), ('FullBadString', ()),
         ('FullScanError', (NUM, BYTES))]),
    'full_pipeline_failure': (
        'Export_c', '68c72cad83aa0395942494e35192ad39e3df51b526884c66787d1870cb3c0bda',
        _type('full_pipeline_failure'),
        [('FullFrontendFailure', (_type('full_failure'),)), ('FullCheckerFailure', (_type('kernel_error'),))]),
}
BEFORE = {
    'scan_result': 'scan_result_map', 'scan_step': 'scan_result_map', 'scan_value': 'scan_result_map',
    'full_line': 'scan_payloads', 'full_failure': 'full_bind', 'full_pipeline_failure': 'full_runPipeline',
}


def keys(name):
    unit = SCHEMAS[name][0]
    return [unit + '.' + name + suffix for suffix in ('_INDUCT','_RECURSION')]


def promote(rows):
    """Convert the six inventory records only after matching all source schemes."""
    require([row['name'] for row in rows] == list(SCHEMAS), 'changed frontend type inventory')
    result = []
    for row in rows:
        name = row['name']
        unit, digest, ty, clauses = SCHEMAS[name]
        require(row['inventory_only'] is True and row['unit'] == unit and row['witnesses'] == keys(name)
                and sha256(row['quotation'].encode()).hexdigest() == row['quotation_sha256'] == digest
                and row['constructors'] == [dict(name=c) for c,_ in clauses],
                'different frontend specification ' + name)
        result.append(dict(unit=unit, name=name, arity=len(ty[2]), quotation=row['quotation'],
                           quotation_sha256=digest, witnesses=keys(name),
                           constructors=[dict(name=c,tag=i,arity=len(fields))
                                         for i,(c,fields) in enumerate(clauses)]))
    return result


def witnesses(ty, clauses):
    p, x, g = ('v', 'P', _fun(ty, BOOL)), ('v','x',ty), ('v','g',_fun(ty,Z))
    cases, fs, equations = [], [], []
    for name, fields in clauses:
        args = _variables(fields)
        c = _app(('c',name,_fun(*fields,ty)), *args)
        f = ('v', 'f_' + name, _fun(*fields,Z))
        cases.append(_all(args, _app(p,c)))
        fs.append(f)
        equations.append(_all(args, _eq(Z, _app(g,c), _app(f,*args))))
    return (_all([p], _implies(_join('/\\',*cases), _all([x],_app(p,x)))),
            _all(fs, _bind('?', [g], _join('/\\',*equations))))


def layout(clauses):
    """HOL ind_types.ml takes the ordered multiset union, right to left."""
    slots = []
    for _,fields in reversed(clauses):
        for ty in fields:
            if ty in slots:
                slots.remove(ty)
        slots = list(fields) + slots
    require(slots, 'expected a nonempty frontend payload')
    return slots


def body(ty, slots, index, fields):
    """Use first available field of a matching type, then choice defaults."""
    args = _variables(fields)
    unused, values = args.copy(), []
    for slot in slots:
        v = next((x for x in unused if x[2] == slot), None)
        if v:
            unused.remove(v)
            values.append(v)
        else:
            values.append(_app(('c','@',_fun(_fun(slot,BOOL),slot)),_bind(None,[('v','v',slot)],('c','T',BOOL))))
    require(not unused, 'missing constructor field')
    payload, shape = values[-1], slots[-1]
    for value, field in reversed(list(zip(values[:-1],slots[:-1],strict=True))):
        product = _type('prod',field,shape)
        payload = _app(('c',',',_fun(field,shape,product)),value,payload)
        shape = product
    tag = _app(('c','NUMERAL',_fun(NUM,NUM)),('c','_0',NUM))
    for _ in range(index):
        tag = _app(('c','SUC',_fun(NUM,NUM)),tag)
    space = _type('recspace',shape)
    tail = _bind(None,[('v','n',NUM)],('c','BOTTOM',space))
    model = _bind(None,args,_app(('c','CONSTR',_fun(NUM,shape,_fun(NUM,space),space)),
                                 tag,payload,tail))
    mk = ('c','_mk_' + ty[1],_fun(space,ty))
    return _bind(None,args,_app(mk,_app(model,*args)))


def simple(name, state, rhs, proofs):
    """Check one nonrecursive datatype, including polymorphic ScanResult and ScanStep."""
    require(name in SCHEMAS and name != 'scan_value', 'wrong simple type')
    _, _, ty, clauses = SCHEMAS[name]
    constants = state['constants']
    slots = layout(clauses)
    space = _type('recspace',_nested('prod',*slots))
    mk, dest = '_mk_' + name, '_dest_' + name
    require(state['types'].get(name) == len(ty[2]) and constants.get(mk) == _fun(space,ty)
            and constants.get(dest) == _fun(ty,space), 'wrong frontend bijection ' + name)
    aliases = {}
    for i,(c,fields) in enumerate(clauses):
        alias = rhs.get(c)
        require(alias and alias[0] == 'c' and re.fullmatch(r'_[0-9]+',alias[1])
                and alias[1] not in aliases.values() and constants.get(c) == alias[2] == _fun(*fields,ty)
                and constants.get(alias[1]) == alias[2]
                and rhs.get(alias[1]) == _alpha(body(ty,slots,i,fields)), 'wrong constructor ' + c)
        aliases[c] = alias[1]
    for key, expected in zip(keys(name),witnesses(ty,clauses),strict=True):
        require(_term(proofs[key],state['types'],constants,0)['alpha'] == _alpha(expected),
                'wrong frontend datatype witness ' + key)
    defs = [*aliases.values(), *aliases]
    return [name], [mk,dest,*defs], defs


def verify(before, after, proofs, heads, verify_scan_value):
    """Interleave every ordinary head with each datatype's full internal registrations."""
    require(len(heads) == len(set(heads)) == 208 and set(BEFORE.values()) <= set(heads),
            'missing ordinary frontend declaration')
    return _verify(before,after,proofs,heads,verify_scan_value)


def verify_diagnostic(before, after, proofs, verify_scan_value):
    """Check only the isolated six-type diagnostic. No replay or source credit."""
    summary, rhs = _verify(before,after,proofs,None,verify_scan_value)
    require(not rhs and (summary['new_constants'],summary['new_definitions']) == (72,54),
            'wrong six-type diagnostic registration count')
    return dict(summary,proof_acceptance=False,registry_credit=0)


def _verify(before, after, proofs, heads, verify_scan_value):
    require(list(proofs) == [k for t in SCHEMAS for k in keys(t)], 'wrong type witness sequence')
    prior, current = before['terms'], after['terms']
    for key in ('AXIOM','REWRITE'):
        _same_terms(prior[key],current[key],'changed ' + key)
    n = len(current['DEFINITION']) - len(prior['DEFINITION'])
    require(n > 0, 'missing frontend definitions')
    _same_terms(prior['DEFINITION'],current['DEFINITION'][n:],'changed prior definitions')
    rhs = _definitions(current['DEFINITION'][:n],after['constants'])
    types = _extension(before,after,'type_rows')
    constants = _extension(before,after,'constant_rows')
    sequence, named_types, new_consts, new_defs = {}, [], [], []
    for name,(_,_,ty,clauses) in SCHEMAS.items():
        require(after['types'].get(name) == len(ty[2])
                and all(after['constants'].get(c) == _fun(*fields,ty) for c,fields in clauses),
                'specialized frontend constructor ' + name)
        if name == 'scan_value':
            result = verify_scan_value(before,after,proofs)
        else:
            result = simple(name,after,rhs,proofs)
        added,created,defined = result
        named_types.extend(added)
        if heads is None:
            new_consts.extend(created)
            new_defs.extend(defined)
        else:
            sequence.setdefault(BEFORE[name],[]).append((created,defined))
    if heads is None:
        heads = []
    for head in heads:
        for created,defined in sequence.pop(head,[]):
            new_consts.extend(created)
            new_defs.extend(defined)
        new_consts.append(head)
        new_defs.append(head)
    require(not sequence and len(named_types) == len(set(named_types))
            and types == [(t,len(SCHEMAS[t][2][2]) if t in SCHEMAS else 0) for t in reversed(named_types)],
            'wrong frontend type order')
    require(len(set(new_consts)) == len(new_consts) and [n for n,_ in constants] == new_consts[::-1],
            'wrong frontend constant order')
    require(len(set(new_defs)) == len(new_defs) and list(rhs) == new_defs[::-1],
            'wrong frontend definition order')
    links = {c:rhs[c][1] for _,_,_,clauses in SCHEMAS.values() for c,_ in clauses}
    bijections = [p+t for t in named_types for p in ('_mk_','_dest_')]
    require(set(new_consts)-set(new_defs) == set(bijections) and set(new_defs) <= set(new_consts)
            and len(set(links.values())) == len(links), 'unaccounted frontend body or alias')
    result = dict(new_constants=len(constants),new_definitions=n,new_types=dict(reversed(types)),
                  constructor_links=links,bijections=sorted(bijections),witnesses=list(proofs),
                  full_port_complete=False)
    return result, {head:rhs[head] for head in heads}
