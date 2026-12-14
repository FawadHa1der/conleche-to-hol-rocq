#!/usr/bin/env python3
"""Account for the stage 2 HOL registrations after the normal replay audit."""
import argparse
import json
from pathlib import Path
import re
import sys

import hol_stage2_linux_audit_v1 as terms
from hol_stage2_linux_audit_v1 import require
from hol_stage2_inductives import check_inductives
from replay_hol_stage2 import CONTRACT, prefix_digest, state_from_log
from hol_stage2_fresh_types import check_fresh_types

# The three define_type calls in source_cached_control and source_major_branches.
# For each constructor give its type, number of fields and position in that type.
CONSTRUCTORS = {
    'SourceModeMemos': ('source_mode_memos', 6, 0),
    'SourceCachedState': ('source_cached_state', 9, 0),
    'SourceMajorK': ('source_major_branch', 0, 0),
    'SourceMajorEta': ('source_major_branch', 0, 1),
    'SourceMajorAnd': ('source_major_branch', 0, 2),
}


def source_bindings(build, contract):
    """Locate the quoted statement at the named binding and in the audit table."""
    auditor = (build / 'native_dynamic_restore_stage2_export_audit.ml').read_text()
    for table in ('exact_export_quotations', 'exact_declaration_quotations'):
        offset = 0
        for row in contract[table]:
            local = row.get('local_name', row['name'])
            full = row['unit'] + '.' + local
            source = (build / (row['unit'].lower() + '.ml')).read_text()
            matches = list(re.finditer(r'^let\s+' + re.escape(local) + r'\s*=\s*([^\x60]+)\x60([^\x60]*)\x60',
                                       source, re.M))
            require(len(matches) == 1 and matches[0][2] == row['quotation'],
                    'missing or changed source quotation ' + full)
            prefix = matches[0][1].strip()
            if table == 'exact_export_quotations':
                require(re.fullmatch(r'prove\s*\(', prefix) and full == row['name'], 'bad proof binding ' + full)
                entry = f'("{full}", {json.dumps(row["quotation"])})'
            else:
                require(prefix.split()[0] == row['kind'], 'bad definition binding ' + full)
                close = 'true' if row['expected_term_operation'] == 'universal_close_free_variables' else 'false'
                entry = f'("{full}", {close}, {json.dumps(row["quotation"])}, {full})'
            require(auditor.count(entry) == 1 and entry in auditor[offset:], 'audit binding changed ' + full)
            offset = auditor.index(entry) + len(entry)


def applications(tree):
    args = []
    while tree[0] == 'a':
        args.append(tree[2])
        tree = tree[1]
    return tree, args[::-1]


def number(tree):
    marker, args = applications(tree)
    require(marker[:2] == ('c', 'NUMERAL') and len(args) == 1, 'expected numeral')
    def bits(t):
        if t[:2] == ('c', '_0'):
            return 0
        op, fields = applications(t)
        require(op[:2] in (('c', 'BIT0'), ('c', 'BIT1')) and len(fields) == 1, 'bad bit')
        return 2 * bits(fields[0]) + int(op[1] == 'BIT1')
    return bits(args[0])


def recursive_equation(name, rhs, state):
    # Remove exactly the choice and specification binders. The only
    # permitted reference to either is the application g n.
    op, args = applications(rhs[2])
    require(op[:2] == ('c', '!') and len(args) == 1 and args[0][0] == 'l',
            'missing specification universal ' + name)
    def replace(tree, depth):
        if tree[0] == 'a':
            if tree[1][:2] == ('bound', depth + 1) and tree[2][:2] == ('bound', depth):
                return ('c', name, state['constants'][name])
            return ('a', replace(tree[1], depth), replace(tree[2], depth))
        if tree[0] == 'l':
            return ('l', tree[1], replace(tree[2], depth + 1))
        require(tree[0] != 'bound' or tree[1] < depth, 'stray specification variable ' + name)
        return tree
    return replace(args[0][2], 0)


def check_declaration(name, kind, encoded, rhs, state):
    if kind == 'new_recursive_definition':
        # new_specification chooses a function, then applies it to the
        # right-nested tuple of character codes for the registered name.
        op, args = applications(rhs)
        require(op[:2] == ('c', '@') and len(args) == 2 and args[0][0] == 'l',
                'expected a choice-based definition for ' + name)
        code = args[1]
        for ch in name[:-1]:
            pair, fields = applications(code)
            require(pair[:2] == ('c', ',') and len(fields) == 2 and number(fields[0]) == ord(ch),
                    'bad specification code for ' + name)
            code = fields[1]
        require(number(code) == ord(name[-1]), 'bad last character for ' + name)
        equation = terms._term(encoded, state['types'], state['constants'], 0)['alpha']
        require(recursive_equation(name, args[0], state) == equation, 'recursive predicate differs ' + name)
        return
    require(kind == 'new_definition', 'unrecognized registration ' + name)
    decoder = terms.Decoder(bytes.fromhex(encoded), state['types'], state['constants'])
    _, _, term = decoder.term()
    decoder.finish()
    while term[0] == 'a' and term[1][:2] == ('c', '!') and term[2][0] == 'l':
        term = term[2][2]
    eq, sides = applications(term)
    require(eq[:2] == ('c', '=') and len(sides) == 2, 'bad defining equation ' + name)
    head, params = applications(sides[0])
    require(head[:2] == ('c', name) and all(v[0] == 'v' for v in params), 'unexpected pattern ' + name)
    body = sides[1]
    for param in reversed(params):
        body = ('l', param, body)
    require(terms._alpha(body) == rhs, 'definition differs from declaration ' + name)


def registrations(old, new, contract, audit):
    """Check the definitions at the primitive level, including generated names."""
    before = terms.validate_full_state(old)
    after = terms.validate_full_state(new)
    extra_types = {name: arity for name, arity in after['types'].items() if name not in before['types']}
    require(extra_types == {ty: 0 for ty, _, _ in CONSTRUCTORS.values()}, 'unexpected type extension')
    constants = set(after['constants']) - set(before['constants'])
    declarations = [re.search(r'\bsource_\w+', row['quotation'])[0]
                    for row in contract['exact_declaration_quotations']]
    require(len(set(declarations)) == len(declarations) == 37, 'duplicate declaration head')
    # Each define_type uses new_basic_type_definition for the two bijection
    # constants. These six names have no ordinary constant-definition row.
    bijections = {prefix + ty for prefix in ('_mk_', '_dest_') for ty in extra_types}
    # The inductive relation has three witnesses and one underlying definition.
    public = set(declarations) | {'source_hRun'} | set(CONSTRUCTORS)
    generated = constants - public - bijections
    require(len(generated) == len(CONSTRUCTORS) and
            all(re.fullmatch(r'_[0-9]+', name) for name in generated),
            'unexpected generated constructors')
    require(constants == public | generated | bijections, 'missing constant registration')
    definitions = after['terms']['DEFINITION']
    count = len(definitions) - len(before['terms']['DEFINITION'])
    require(count == len(public | generated), 'wrong number of new definitions')
    terms._same_terms(before['terms']['DEFINITION'], definitions[count:], 'old definition changed')
    rhs = {}
    for row in definitions[:count]:
        op, args = applications(row['alpha'])
        require(row['free_variables'] == 0 and op[:2] == ('c', '=') and len(args) == 2
                and args[0][0] == 'c', 'expected closed basic definition')
        name = args[0][1]
        require(name not in rhs and args[0][2] == after['constants'][name], 'duplicate or mistyped head')
        rhs[name] = args[1]
    require(set(rhs) == public | generated, 'definition heads do not match new constants')
    check_inductives(rhs, after, audit)
    require(list(rhs) == [n for n, _ in after['constant_rows'] if n in constants - bijections],
            'definition and constant order differ')
    for ty in extra_types:
        mk, dest = (after['constants'][p + ty] for p in ('_mk_', '_dest_'))
        require(mk[:2] == dest[:2] == ('con', 'fun') and mk[2][1] == ('con', ty, ())
                and mk[2][0][:2] == ('con', 'recspace') and mk[2] == dest[2][::-1],
                'wrong abstraction/representation types ' + ty)
    for name, row, evidence in zip(declarations, contract['exact_declaration_quotations'],
                                   audit['declarations'], strict=True):
        check_declaration(name, row['kind'], evidence['actual']['hex'], rhs[name], after)
    links = {}
    for name, (ty, arity, tag) in CONSTRUCTORS.items():
        alias = rhs[name]
        require(alias[0] == 'c' and alias[1] in generated and alias[2] == after['constants'][name],
                'unexpected public constructor alias ' + name)
        links[name] = alias[1]
        body = rhs[alias[1]]
        for _ in range(arity):
            require(body[0] == 'l', 'missing constructor field ' + name)
            body = body[2]
        head, args = applications(body)
        require(head[:2] == ('c', '_mk_' + ty) and len(args) == 1, 'wrong representation ' + name)
        model = args[0]
        # The fields of record constructors are passed to a lambda model.
        if arity:
            model, fields = applications(model)
            require(len(fields) == arity and [v[:2] for v in fields] ==
                    [('bound', i) for i in reversed(range(arity))], 'field order ' + name)
            for _ in range(arity):
                require(model[0] == 'l', 'missing internal constructor binder')
                model = model[2]
        constructor, parts = applications(model)
        require(constructor[:2] == ('c', 'CONSTR') and len(parts) == 3, 'missing CONSTR model ' + name)
        payload, tail = parts[1:]
        require(tail[0] == 'l' and tail[1] == ('con', 'num', ()) and tail[2][:2] == ('c', 'BOTTOM'),
                'wrong recursive tail ' + name)
        if arity:
            for field in fields[:-1]:
                pair, args = applications(payload)
                require(pair[:2] == ('c', ',') and len(args) == 2 and args[0] == field,
                        'wrong record payload ' + name)
                payload = args[1]
            require(payload == fields[-1], 'wrong final field ' + name)
        else:
            choose, values = applications(payload)
            require(choose[:2] == ('c', '@') and len(values) == 1 and
                    values[0][:2] == ('l', terms.BOOL) and values[0][2][:2] == ('c', 'T'),
                    'wrong nullary payload ' + name)
        numeral = parts[0]
        for _ in range(tag):
            succ, arg = applications(numeral)
            require(succ[:2] == ('c', 'SUC') and len(arg) == 1, 'bad constructor tag ' + name)
            numeral = arg[0]
        require(number(numeral) == 0, 'wrong constructor tag ' + name)
    require(set(links.values()) == generated, 'aliased generated constructor')
    return {'declarations': declarations, 'relation': 'source_hRun', 'constructor_links': links,
            'bijections': sorted(bijections), 'new_types': extra_types,
            'new_constants': len(constants), 'new_definitions': count, 'full_port_complete': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('log', type=Path)
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    with args.log.open('rb') as stream:
        prefix_digest(stream)
        text = stream.read().decode()
    before = state_from_log(text, 'BASELINE')
    after = state_from_log(text, 'POSTAUDIT')
    raw = CONTRACT.read_bytes()
    audit = terms.audit_log(text, raw, before, after)
    contract = terms.contract_from_bytes(raw)
    source_bindings(args.log.parents[2], contract)
    rename = check_fresh_types(text, after, audit)
    delta = registrations(before, after, contract, audit)
    delta.update(source_exports=len(audit['exports']), source_declarations=len(audit['declarations']),
                 generated_type_renamings={k: [r['parse'], r['kernel']] for k, r in rename.items()},
                 scope='Registration review only. Authenticate runner, receipts and prefix separately.')
    print(json.dumps(delta, indent=2))


if __name__ == '__main__':
    main()
