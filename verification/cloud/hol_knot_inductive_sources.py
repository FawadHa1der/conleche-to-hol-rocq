"""Closed source selection for the four HOL list-run relations in rows 568–1350."""
from pathlib import Path
import hashlib
import re
import sys

import hol_knot_sources as base
from hol_knot_sources import require
from hol_knot_after_sources import PIN_UNIT
from check_hol_stage3_delta import source_bindings as normal_bindings

# Row, ML unit, kernel head, ML witness prefix, SHA-256 of the original rules.
SPECS = {
    568: ('Source_fueled_run', 'source_fueledRun', 'source_fueled_run',
          'ab8951efb75feaff3b235639a4d616f6041a707997fba118c2d2c4f25d5a7e42'),
    1308: ('Source_split_trace', 'source_splitInstallRun', 'source_split_install_run',
           '5746047f285aa7e92e19324dec7a0fa1582a039ecf89da36fc9f626dc3cb6519'),
    1314: ('Source_fueled_split', 'source_fueledSplitRun', 'source_fueled_split_run',
           '7d09962d1ad340ff5eec5fa7b120ccf547edd50bfc40dcc1ca9a315194c21392'),
    1349: ('Source_actual_cached_install_run', 'source_actualCachedInstallRun',
           'source_actual_cached_install_run',
           '7445e691f32b472519fd2d1f2d674f35eab3ecb3e645e8b8be3298cdb6790fd6'),
}
UNION = {
    'c_unionTagged': 'e86e6a4766ed9fbff0566bee67b148c0e1206ca95212f1a33a99dd6cfc8186ca',
    'c_unionSet': '130d0e4fecc51bdfcfa0466a4b729a0c3e33d18d13a172fca5dcb7399c6772ed',
}
TRIPLE = re.compile(r'^let\s+(\w+)\s*,\s*(\w+)\s*,\s*(\w+)\s*=\s*'
                    r'new_inductive_definition\s*\x60([^\x60]+)\x60\s*;;', re.M)
SPLIT = 'source_split_pending'
SPLIT_UNIT = 'Source_split_install'
SPLIT_SHA = 'a2f888cce7466e4a35ed6a24c1871d0dbd05ef745947a95cd7e0bb3538957aea'


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def relation(row, source, plain):
    i = row['order']
    unit, head, prefix, digest = SPECS[i]
    names = [prefix + '_' + s for s in ('rules', 'induct', 'cases')]
    found = list(TRIPLE.finditer(source))
    require(unit == row['unit'] and len(found) == 1 and list(found[0].groups()[:3]) == names
            and sha(found[0][4]) == digest, 'changed source relation ' + unit)
    # In all four units the relation is the first registration.
    require(not base.QUOTED.search(source[:found[0].start()])
            and len(re.findall(r'\bnew_inductive_definition\b', plain)) == 1,
            'unexpected relation registration order or count')
    return dict(order=i, unit=unit, head=head, kind='new_inductive_definition',
                quotation=found[0][4], quotation_sha256=digest,
                witnesses=[unit + '.' + n for n in names])


def bindings(row, source, plain):
    """Inspect all operations. Pass ordinary bindings to the pinned base selector."""
    unit = row['unit']
    require(not re.search(r'\b(?:remove_type_abbrev|the_inductive_definitions)\b', plain),
            'unexpected parser or inductive registry mutation')
    if row['order'] in SPECS:
        relation(row, source, plain)
        plain = re.sub(r'\bnew_inductive_definition\b', ' ', plain)
    if row['order'] != 716:
        return base.bindings(row, source, plain)
    require(unit == 'Source_union_rec', 'wrong union unit')
    declarations = []
    for n, kind, quote in base.QUOTED.findall(source):
        if kind.startswith('prove'):
            continue
        require(kind == 'new_definition' and quote.startswith(n + ' ') and sha(quote) == UNION.get(n),
                'changed disjoint union declaration')
        declarations.append(dict(unit=unit, name=unit + '.' + n, local_name=n, kind=kind,
                                 head=n, quotation=quote, quotation_sha256=sha(quote)))
    require([r['head'] for r in declarations] == list(UNION) and
            len(re.findall(r'\bnew_definition\b', plain)) == 2, 'wrong union declaration count')
    # Both ordinary declarations have already been accounted for byte-for-byte.
    proofs, other, types = base.bindings(row, re.sub(r'\bnew_definition\b', ' ', source),
                                        re.sub(r'\bnew_definition\b', ' ', plain))
    require(not other and not types, 'extra union registrations')
    return proofs, declarations, []


def visibility(row, plain, names, get):
    if row['order'] != 735:
        return base.visibility(row, plain, names)
    # Nat_install.Make is a functor. Opening Nat_install does not bind its
    # inner ST_PIV_CONGR. Con_leche exports the named proof directly.
    unit, symbol = 'Source_call_domain_reading', 'ST_PIV_CONGR'
    nat, _plain, _names = get('Nat_install')
    con, _, _ = get('Con_leche')
    require(row['unit'] == unit and {u for u in names if symbol in names[u]}
            == {'Con_leche', 'Nat_install'} and names['Nat_install'][symbol] == 1
            and re.search(r'^module Make \(Checker : sig val facts : \(string \* thm\) list end\) = struct'
                          r'.*?^let ST_PIV_CONGR = fact "ST_PIV_CONGR";;.*?^end;;\s*\Z', nat, re.M | re.S)
            and re.search(r'^let ST_PIV_CONGR = prove\b', con, re.M),
            'unreviewed theorem collision at row 735')
    names = dict(names)
    names['Nat_install'] = names['Nat_install'].copy()
    del names['Nat_install'][symbol]
    result = base.visibility(row, plain, names)
    result['resolution'] = dict(symbol=symbol, chosen='Con_leche', other='Nat_install.Make',
                                reason='the second binding is internal to a functor')
    return result


def select(first, last, available, inputs=None):
    require(568 <= first <= last <= 1350, 'outside reviewed inductive segment')
    plan = base.select(first, last, available, inputs, segment=sys.modules[__name__])
    relations = []
    for row in plan['ordered_sources']:
        if row['order'] in SPECS:
            src = row['source']
            data = base.read(base.local(src['path']), src['sha256'], plan['inputs'])
            relations.append(relation(row, *base.source_text(data, row['unit'])))
    plan['expected_inductive_bindings'] = relations
    check_plan(plan)
    return plan


def check_plan(plan):
    first, last = plan['first'], plan['last']
    require(568 <= first <= last <= 1350 and not plan['expected_abbreviations'],
            'invalid relation segment')
    sources = plan['ordered_sources']
    require([r['order'] for r in sources] == list(range(first, last+1))
            and len({r['unit'] for r in sources}) == len(sources), 'missing or repeated source')
    rows = plan['expected_inductive_bindings']
    require([r['order'] for r in rows] == [i for i in SPECS if first <= i <= last],
            'missing or extra relation')
    for row in rows:
        unit, head, prefix, digest = SPECS[row['order']]
        names = [unit + '.' + prefix + '_' + s for s in ('rules', 'induct', 'cases')]
        require(row['unit'] == unit == sources[row['order']-first]['unit'] and row['head'] == head
                and row['kind'] == 'new_inductive_definition' and row['witnesses'] == names
                and row['quotation_sha256'] == digest == sha(row['quotation']),
                'changed inductive binding ' + unit)
    types = plan['expected_type_bindings']
    require(len(types) == int(first <= 1307 <= last), 'wrong datatype count')
    if types:
        t, = types
        require(sources[1307-first]['unit'] == SPLIT_UNIT == t['unit'] and t['name'] == SPLIT
                and sha(t['quotation']) == t['quotation_sha256'] == SPLIT_SHA
                and t == base.datatype(SPLIT_UNIT, SPLIT+'_INDUCT', SPLIT+'_RECURSION', t['quotation']),
                'changed pending datatype')
    require(plan['expected_type_witnesses'] == [n for t in types for n in t['witnesses']],
            'wrong datatype witness names')
    bindings = plan['expected_exact_declaration_bindings']
    public = plan['expected_exact_exports'] + bindings
    heads = [r['head'] for r in bindings + rows] + [c['name'] for t in types for c in t['constructors']]
    keys = ([r['name'] for r in public] + plan['expected_type_witnesses']
            + [n for r in rows for n in r['witnesses']])
    require(len(set(heads)) == len(heads) and len(set(keys)) == len(keys),
            'duplicate declaration or witness')
    require([n for r in sources for n in r['expected_exports']] ==
            [r['name'] for r in plan['expected_exact_exports']] and
            [n for r in sources for n in r['declaration_bindings']] == [r['name'] for r in bindings]
            and [n for r in sources for n in r['type_bindings']] == [t['name'] for t in types],
            'out-of-order source bindings')
    require(all(r['name'] == r['unit'] + '.' + r['local_name']
                and sha(r['quotation']) == r['quotation_sha256'] for r in public),
            'changed source record')


def source_bindings(build, plan):
    """Apply the ordinary checker, then compare every unit's complete binding set."""
    check_plan(plan)
    normal_bindings(build, plan)
    actual = ([], [], [], [])
    # Use the original pinned catalog for export names and arrays, even when
    # checking an independently staged copy.
    import json
    catalog = json.loads(base.read(base.PLAN, base.PLAN_SHA256, {}))['ordered_units']
    for row in plan['ordered_sources']:
        unit = row['unit']
        src = row['source']
        archived = catalog[row['order']-1]
        require(archived['unit'] == unit and archived['host_source'] == src['path']
                and archived['host_source_sha256'] == src['historical_sha256']
                and row['original_export_arrays'] == archived['export_arrays'],
                'changed source provenance ' + unit)
        path = Path(build) / (unit.lower() + '.ml')
        require(not path.is_symlink(), 'linked source ' + unit)
        data = base.read(path, src['sha256'], {})
        require(data == base.read(base.local(src['path']), src['sha256'], {}),
                'staged source differs ' + unit)
        clean, plain = base.source_text(data, unit)
        for dst, entries in zip(actual[:3], bindings(archived, clean, plain), strict=True):
            dst.extend(entries)
        if row['order'] in SPECS:
            actual[3].append(relation(row, clean, plain))
    for table, entries in zip(('expected_exact_exports', 'expected_exact_declaration_bindings',
                               'expected_type_bindings', 'expected_inductive_bindings'), actual, strict=True):
        require(plan[table] == entries, 'staged binding mismatch ' + table)
