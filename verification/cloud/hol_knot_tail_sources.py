"""Review source forms in the last 54 prerequisites and 13 new targets.

This inventory checks the archived dependency graph, bytes, local proof
bindings and named array entries. It cannot be used as a replay plan. The
unquoted generated definition and recursive types need separate kernel audits.
"""
from collections import Counter
import hashlib
import json
import re
import sys

import hol_knot_sources as base
from hol_knot_inductive_sources import TRIPLE
from hol_stage2_linux_audit_v1 import require

PIN_UNIT = None  # No nat_pin_set registration in this range.
PRELUDE = '271aac666fe8b7636bd97fbcb84fb912c0d90095cec0cb8c8fa6c4811b335159'
COMMITTED = '75c8dc4c53b788a2940439af65f6ae4895c8fabea4b9aa9ccfde4ec8269fa231'
PACKET = 'new_type_abbrev("source_pub_packet",`:num#source_pub_result#bool`);;'
DIRECT = {
    1351: ('Scan', 5, 127, 7, 4),
    1352: ('Export_c', 9, 30, 11, 2),
    1353: ('Full_false', 8, 2, 0, 0),
    1368: ('Source_prelude_bytes', 0, 2, 0, 0),
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def prelude(source):
    match = re.search(r'let bytes=\[\n((?:  \[[0-9;]+\];\n)*  \[[0-9;]+\])\] in', source)
    require(match and source.count('let bytes=') == 1, 'unknown prelude byte table')
    lines = re.findall(r'^  \[([0-9;]+)\]', match[1], re.M)
    payload = b''.join(bytes(map(int, line.split(';'))) + b'\n' for line in lines)
    require(len(lines) == 253 and len(payload) == 15700
            and hashlib.sha256(payload).hexdigest() == PRELUDE, 'different prelude bytes')
    return dict(lines=len(lines), bytes=len(payload), sha256=PRELUDE)


def direct(row, source, plain):
    """Files without an array. Preserve proof names separately from exports."""
    i = row['order']
    unit, proofs, definitions, recursions, datatypes = DIRECT[i]
    require(row['unit'] == unit and not row['standard_export_array_found']
            and not row['export_arrays'], 'unexpected direct unit')
    local = base.ml_names(plain)
    require(all(count == 1 for count in local.values()), 'shadowed binding in ' + unit)
    exp, dec, ty, ops = [], [], [], Counter()
    if i == 1368:
        payload = prelude(source)
        name = 'SOURCE_BUILTIN_PRELUDE_LINES'
        dec.append(dict(unit=unit, name=unit + '.' + name, local_name=name, kind='new_definition',
                        head='source_builtinPreludeLines', generated_byte_table=payload))
        ops['new_definition'] += 1
    for name, form, quote in base.QUOTED.findall(source):
        op = re.match(base.IDENT, form)[0]
        ops[op] += 1
        item = dict(unit=unit, name=unit + '.' + name, local_name=name,
                    quotation=quote, quotation_sha256=sha(quote))
        if op == 'prove':
            exp.append(dict(item, export_array=None))
        else:
            head = re.match(r'\s*\(?\s*(?:![^.]+\.\s*)*((?:sk|source|full|scan)_\w+)\b', quote)
            require(head, 'unknown equation ' + item['name'])
            dec.append(dict(item, head=head[1], kind=op))
    for induct, recursion, quote in base.DATATYPE.findall(source):
        name, _, rhs = quote.partition('=')
        name = name.strip()
        require(induct == name + '_INDUCT' and recursion == name + '_RECURSION',
                'wrong witnesses ' + name)
        constructors = [dict(name=part.split()[0]) for part in rhs.split('|')]
        ty.append(dict(unit=unit, name=name, quotation=quote, quotation_sha256=sha(quote),
                       constructors=constructors, witnesses=[unit + '.' + n for n in (induct, recursion)],
                       inventory_only=True))
        ops['define_type'] += 1
    expected = Counter(prove=proofs, new_definition=definitions,
                       new_recursive_definition=recursions, define_type=datatypes)
    observed = Counter(re.findall(r'\b(?:prove|define|define_type|new_\w+|mk_thm)\b', plain))
    names = {r['local_name'] for r in exp + dec}
    names.update(n.split('.')[1] for r in ty for n in r['witnesses'])
    if i == 1352:
        names.add('FULL_KEEP_UPDATE_TAC')
    require(ops == expected == observed and names == set(local), 'unaccounted binding in ' + unit)
    return exp, dec, ty


def visibility(row, plain, names, get):
    return base.visibility(row, plain, names)


def bindings(row, source, plain):
    i = row['order']
    require(not re.search(r'\b(?:remove_type_abbrev|the_inductive_definitions)\b', plain),
            'unexpected registry mutation')
    if i in DIRECT:
        return direct(row, source, plain)
    if i == 1393:
        matches = TRIPLE.findall(source)
        names = ['source_actual_cached_committed_' + s for s in ('rules', 'induct', 'cases')]
        require(len(matches) == plain.count('new_inductive_definition') == 1
                and list(matches[0][:3]) == names and sha(matches[0][3]) == COMMITTED,
                'changed committed relation')
        plain = plain.replace('new_inductive_definition', ' ')
    if i == 1394:
        require(source.count(PACKET) == plain.count('new_type_abbrev') == 1, 'changed publication abbreviation')
        plain = plain.replace('new_type_abbrev', ' ')
    return base.bindings(row, source, plain)


def planned_prefix(rows, first):
    external = {u for r in rows[first-1:] for u in r['dependency_units']} - {r['unit'] for r in rows}
    return [r['unit'] for r in rows[:first-1]] + sorted(external)


def inventory():
    rows = json.loads(base.read(base.PLAN, base.PLAN_SHA256, {}))['ordered_units']
    require(len(rows) == 1417 and [r['order'] for r in rows if r['role'] == 'new_target']
            == list(range(1405, 1418)), 'changed target boundary')
    plan = base.select(1351, 1417, planned_prefix(rows, 1351), segment=sys.modules[__name__])
    exports = plan['expected_exact_exports']
    dec = plan['expected_exact_declaration_bindings']
    generated, = [d['generated_byte_table'] for d in dec if 'generated_byte_table' in d]
    require(all(r['source']['historical_sha256'] == r['source']['sha256']
                for r in plan['ordered_sources']), 'unexpected tail source edit')
    return dict(last_row=len(rows), origins_after_64=len(rows)-64, origins_after_1350=len(rows)-1350,
                roles=dict(Counter(r['role'] for r in rows[1350:])),
                sources=len(plan['ordered_sources']), array_exports=sum(bool(e['export_array']) for e in exports),
                direct_proofs=[e['name'] for e in exports if not e['export_array']],
                declarations=dict(Counter(d['kind'] for d in dec)),
                datatypes=[d['name'] for d in plan['expected_type_bindings']],
                inductive_relations={'source_actualCachedCommitted': COMMITTED},
                abbreviations=[PACKET], generated_prelude=generated, inventory_only=True,
                full_port_complete=False, proof_acceptance=False)


if __name__ == '__main__':
    print(json.dumps(inventory(), indent=2))
