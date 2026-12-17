"""Check the two fully polymorphic operation definitions in row 287.

Apply verify after the abbreviation snapshots. Retain the ordinary rows for
knot.audit_records, including all original declaration and registry checks.
Neither the actual theorem nor any registry entry is instantiated here.
"""
import hashlib
from pathlib import Path
import re

from check_hol_stage2_delta import applications
import hol_knot_after_render as base
import hol_knot_multi_types as multi
from hol_stage2_inductives import _app, _fun
from hol_stage2_linux_audit_v1 import _term, require
from linux_job import sha


UNIT = 'Source_nat_recurrence'
ONE, TWO = 'source_natOp1', 'source_natOp2'
# Original constant, binder count, number of distinct generated types, quoted text.
SPECS = {
    UNIT + '.SOURCE_NAT_OP1': (ONE, 4, 4,
        '6d0b77bca11506343ebf20f5be2ed6b6300b65cfa192c02c5de70f7ce3210924'),
    UNIT + '.SOURCE_NAT_OP2': (TWO, 5, 3,
        'c17342c1d42ccc12863dadb288916760e36e21cb912a3375920a89514c9827dc'),
}


def bind(inputs):
    for path, digest in ((Path(base.__file__).resolve(),
                          'e963507ae535540e4d000e01a7bcfeb2fa668fe649bbb5dd9311766a053c6b9f'),
                         (Path(multi.__file__).resolve(),
                          'd1d301fe68133b031a5d312072d5728108dca04e9ce73909769d652b058162f0'),
                         (Path(__file__).resolve(), sha(__file__))):
        require(inputs.setdefault(str(path), digest) == digest == sha(path),
                'changed natural operation checker ' + str(path))


def selected(plan):
    require(198 <= plan['first'] <= 287 <= plan['last'] <= 567, 'outside row 287 segment')
    units = [row for row in plan['ordered_sources'] if row['unit'] == UNIT or row['order'] == 287]
    require(len(units) == 1 and units[0]['order'] == 287 and units[0]['unit'] == UNIT,
            'missing row 287 unit')
    heads = {ONE, TWO}
    entries = [row for row in plan['expected_exact_declaration_bindings']
               if row['name'] in SPECS or row['head'] in heads]
    require([row['name'] for row in entries] == list(SPECS), 'wrong natural operation declarations')
    for row in entries:
        head, _, _, digest = SPECS[row['name']]
        require(row['kind'] == 'new_definition' and row['head'] == head and row['unit'] == UNIT
                and hashlib.sha256(row['quotation'].encode()).hexdigest()
                == row['quotation_sha256'] == digest, 'changed natural operation quotation')
    return list(SPECS)


def render(plan, tag='NAT_'):
    """Retag only protocol emissions. Keep the source tables and quotations intact."""
    require(re.fullmatch('[A-Z][A-Z0-9]*_', tag), 'invalid observer tag')
    names = selected(plan)
    output = base.render(plan, 'PINS_').decode()
    start, branch = 'let check kind name parsed th =', '    if aconv parsed actual then parsed else'
    output_site, end_site = 'Printf.printf "PINS_', 'print_endline "PINS_COMPLETE"'
    require(output.count(output_site) == 4 and output.count(end_site) == 1
            and output.count(start) == output.count(branch) == 1
            and multi.BRANCH.count('NEXT_MULTI_PARSE') == 1, 'changed base natural observer')
    output = output.replace(output_site, 'Printf.printf "' + tag)
    output = output.replace(end_site, 'print_endline "' + tag + 'COMPLETE"')
    table = ';\n'.join(f'  ("{name}",("{SPECS[name][0]}",{SPECS[name][2]}))' for name in names)
    output = output.replace(start,'let multi_types = [\n' + table + ']\n\n' + start)
    guard = multi.BRANCH.replace('NEXT_MULTI_PARSE', tag + 'MULTI_PARSE')
    return output.replace(branch, guard + branch).encode()


def scheme(head, variables):
    """Infer the most general type from the applications in the original equations."""
    if head == ONE:
        a,b,c,d = variables
        return _fun(_fun(a,b,c), _fun(d,a), d,b,c)
    require(head == TWO, 'unrecognized operation')
    a,b,c = variables
    # The same app consumes both the value and the result of the first application.
    return _fun(_fun(a,b,a), _fun(c,a), c,b,b,a)


def variables(tree, name):
    """Rebuild the exact right-hand side from the left-hand bound arguments."""
    head, arity, width, _ = SPECS[name]
    eq = tree
    for _ in range(arity):
        require(eq[0] == 'a' and eq[1][:2] == ('c','!') and eq[2][0] == 'l',
                'wrong number of binders ' + name)
        eq = eq[2][2]
    op, sides = applications(eq)
    require(op[:2] == ('c','=') and len(sides) == 2, 'wrong defining equation ' + name)
    fn, args = applications(sides[0])
    require(fn[:2] == ('c',head) and len(args) == arity
            and all(x[0] == 'bound' for x in args)
            and sorted(x[1] for x in args) == list(range(arity)), 'changed parameter list ' + name)
    ordered = []

    def collect(ty):
        if ty[0] == 'var':
            require(re.fullmatch(r'\?[0-9]+', ty[1]), 'non-generated type ' + name)
            if ty not in ordered:
                ordered.append(ty)
        else:
            for child in ty[2]:
                collect(child)

    collect(fn[2])
    require(len(ordered) == width and fn[2] == scheme(head, ordered), 'wrong source scheme ' + name)
    app, value, c, x, *extra = args
    if head == ONE:
        rhs = _app(app, _app(value,c), x)
    else:
        a,b,d = ordered
        inner = ('c', ONE, scheme(ONE, [a,b,a,d]))
        rhs = _app(app, _app(inner,app,value,c,x), extra[0])
    require(sides[1] == rhs, 'wrong operation body ' + name)
    return ordered


def verify(records, state, plan, tag='NAT_'):
    """Decode independently, reject specialization, and reverse the complete substitution."""
    def decode(raw):
        return _term(raw, state['types'], state['constants'], 0)['alpha']

    ordinary, maps = [], []
    for i, row in enumerate(records):
        if row[0] != tag + 'MULTI_PARSE':
            ordinary.append(row)
            continue
        require(len(row) == 3 and row[1] in SPECS and i+1 < len(records), 'unexpected operation parse')
        _, name, raw = row
        decl = records[i+1]
        require(len(decl) == 6 and decl[:4] == [tag+'DECLARATION', name,'0','0'],
                'misplaced operation parse ' + name)
        original, expected, actual = map(decode, (raw,decl[4],decl[5]))
        source, target = variables(original,name), variables(actual,name)
        require(set(source).isdisjoint(target), 'expected independent generated types ' + name)
        head = SPECS[name][0]
        require(state['constants'][head] == scheme(head,target), 'specialized operation ' + name)
        forward = dict(zip(source,target,strict=True))
        reverse = dict(zip(target,source,strict=True))
        require(multi.substitute(original,forward) == expected == actual
                and multi.substitute(actual,reverse) == original, 'changed operation ' + name)
        maps.append(dict(name=name, raw=raw, mapping={a[1]:b[1] for a,b in forward.items()}))
    require([r['name'] for r in maps] == selected(plan), 'incomplete operation map sequence')
    return ordinary, maps
