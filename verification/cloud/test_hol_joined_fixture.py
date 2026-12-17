"""Combine synthetic states for the four offline audits, without a proof process.

No term, theorem or result here belongs to the accepted proof chain. In
particular the ordinary definitions are dummy scanner/registry test vectors.
"""
from hol_stage2_inductives import _app, _eq, _fun
from hol_stage2_linux_audit_v1 import BOOL
from test_hol_knot_scan_stream import complete as scan_fixture, primitive, raw
from test_hol_knot_bytes_stream import complete as byte_fixture, recursive_rhs
from test_hol_committed_fixture import complete as committed_fixture
from test_hol_final_fixture import complete as final_fixture
import hol_knot_joined as run


def typed_bytes(plan,state,records):
    """Replace four schematic booleans needed as typed dependencies in 1393."""
    rows = {r['head']:r for r in plan['expected_exact_declaration_bindings']}
    signatures = run.committed.SIGNATURES
    matched = rows.keys() & signatures.keys()
    assert len(matched) == 4
    for name in sorted(matched):
        row = rows[name]
        ty = signatures[name]
        choose = ('c','@',_fun(_fun(ty,BOOL),ty))
        body = _app(choose,('l',('v','z',ty),('c','T',BOOL)))
        eq = _eq(ty,('c',name,ty),body)
        rhs = body
        if row['kind'] == 'new_recursive_definition':
            rhs = recursive_rhs(name,ty,eq)
            opened = _eq(ty,('v',name,ty),body)
            event, = [r for r in records if r[:2] == ['BYTES_HEAD',row['name']]]
            event[-1] = raw(opened)
        event, = [r for r in records if r[:2] == ['BYTES_DECLARATION',row['name']]]
        event[-2:] = [raw(eq)]*2
        state['constants'][name] = ty
        constants = state['constant_rows']
        constants[[n for n,t in constants].index(name)] = (name,ty)
        defs = state['terms']['DEFINITION']
        defs[[x['alpha'][1][2][1] for x in defs].index(name)] = primitive(name,ty,rhs,state)


def complete():
    fixtures = [fixture() for fixture in (scan_fixture,byte_fixture,committed_fixture,final_fixture)]
    prior = run.preview_prior()
    prior = [f'Fixture_{i}' for i in range(1811-len(prior))] + prior
    baseline = dict(terms=dict(DEFINITION=[],AXIOM=[],REWRITE=[]))
    for table,name in [('constants','constant_rows'),('types','type_rows')]:
        inherited,added = {},set()
        for old,new,*_ in fixtures:
            inherited.update(old[table])
            added.update(new[table].keys()-old[table].keys())
        baseline[table] = {k:v for k,v in inherited.items() if k not in added}
        baseline[name] = sorted(baseline[table].items())
    base_defs = {}
    for old,new,*_ in fixtures:
        for entry in old['terms']['DEFINITION']:
            key = entry['alpha'][1][2][1]
            if key in baseline['constants']:
                base_defs[key] = entry
    baseline['terms']['DEFINITION'] = list(base_defs.values())
    chain = [baseline]
    parts = []
    for stage,(old,new,plan,records,names,units) in zip(run.SEGMENTS,fixtures,strict=True):
        state = dict(terms=dict(AXIOM=[],REWRITE=[]))
        for table,name in [('constants','constant_rows'),('types','type_rows')]:
            n = len(new[name])-len(old[name])
            state[name] = new[name][:n]+chain[-1][name]
            state[table] = dict(state[name])
            assert len(state[name]) == len(state[table])
        count = len(new['terms']['DEFINITION'])-len(old['terms']['DEFINITION'])
        state['terms']['DEFINITION'] = new['terms']['DEFINITION'][:count]+chain[-1]['terms']['DEFINITION']
        if stage is run.byte:
            typed_bytes(plan,state,records)
        for row in records:
            if row[0] == stage.TAG+'UNITS':
                row[2:] = sorted(prior+units[:units.index(row[1])+1])
        parts.append((chain[-1],state,plan,records,prior,units))
        prior = prior+units
        chain.append(state)
    return parts
