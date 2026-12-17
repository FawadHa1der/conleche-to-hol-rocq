"""Separate two unrelated HOL definitions with the same source spelling.

Only the two later, pinned files are ever transformed. Their ML bindings,
array names and original proof text outside HOL quotations remain intact.
A source comparison never substitutes for check_kernel and the full audit.
"""
from hashlib import sha256
from pathlib import Path
import json
import re

import hol_knot_semantic_order as order
from hol_knot_semantic_order import require, src
from hol_knot_prelude import numeral, serialize
from hol_stage2_inductives import _all, _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import _alpha, _term

OLD = 'source_indexBuild'
NEW = 'source_hoistIndexBuild'
# Local module, exact occurrence count (including tactics), original and staged bytes.
FILES = {
    1364: ('Source_hoist_index', 4,
           'f97a84dce1b12a3bd808f140d89eaf4430e2d8e4cf636333050d521372ff8df1',
           '4843600d5d2f9c1eb783c280d831e674edcac9498e840567ff6b886188d3eedc'),
    1366: ('Source_hoist_targets', 3,
           '2e6b4d3e62ecf04a685edc861e70cfe7502cb0ee7220a78fa025139e46549847',
           'f0f4e86fb5dca93a487093d5f0862e36d536d70f7dcb1bf75a616725a5317943'),
}
DECL = FILES[1364][0] + '.SOURCE_INDEX_BUILD'
USES = {DECL, 'Source_hoist_index.SOURCE_HOIST_EDGES',
        'Source_hoist_index.SOURCE_INDEX_BUILD_BOUNDED',
        'Source_hoist_targets.SOURCE_H_GROUND', 'Source_hoist_targets.SOURCE_H_GROUND_RUN'}
IDENT = re.compile(r"(?<![\w'])[A-Za-z_][\w']*")
NUM, NAME, INFO, DECLARATION = map(_type, ('num', 'kname', 'constant_info', 'kdeclaration'))
ENV = _fun(_type('list', INFO), NAME, _type('option', _type('prod', NUM, INFO)))
DECLS = _type('list', DECLARATION)
INDEX = _type('list', _type('prod', NAME, NUM))
HOIST = _fun(DECLS, INDEX)
FROM = 'source_indexBuildFrom'


def substitute(text, before, after):
    """HOL token replacement only. Preserve primed and longer identifiers."""
    return IDENT.sub(lambda m: after if m[0] == before else m[0], text)


def rewrite(i, data, inverse=False):
    unit, count, original, staged = FILES[i]
    old, new = OLD, NEW
    if inverse:
        old, new, original, staged = new, old, staged, original
    require(sha256(data).hexdigest() == original, 'wrong input digest ' + unit)
    _, plain = src.source_text(data, unit)
    text = data.decode()
    require(IDENT.findall(text).count(old) == count and new not in IDENT.findall(text), 'unexpected source names')

    def literal(match):
        s = match[0]
        return substitute(s, old, new) if s.startswith(chr(96)) else s
    changed = src.LITERAL.sub(literal, text)
    output = changed.encode()
    require(src.source_text(output, unit)[1] == plain and old not in IDENT.findall(changed)
            and IDENT.findall(changed).count(new) == count and sha256(output).hexdigest() == staged,
            'changed source outside the reviewed quotations')
    return output


def stage(i, data):
    if i not in FILES:
        return data
    result = rewrite(i, data)
    require(rewrite(i, result, True) == data, 'noninvertible source change')
    return result


def bindings(i, entries):
    """Apply to per-unit exports or per-unit declarations before building observers."""
    if i not in FILES:
        return entries
    result = []
    for row in entries:
        quote = row['quotation']
        require(row['unit'] == FILES[i][0] and row['name'] == row['unit'] + '.' + row['local_name']
                and sha256(quote.encode()).hexdigest() == row['quotation_sha256']
                and NEW not in quote, 'wrong binding source')
        mapped = substitute(quote, OLD, NEW)
        require((mapped != quote) == (row['name'] in USES)
                and (row.get('head') == OLD) == (row['name'] == DECL)
                and substitute(mapped, NEW, OLD) == quote, 'unexpected association')
        output = dict(row, quotation=mapped, quotation_sha256=sha256(mapped.encode()).hexdigest())
        if row['name'] == DECL:
            require(row['kind'] == 'new_definition', 'not the hoist definition')
            output['head'] = NEW
        result.append(output)
    return result


def equations():
    """Construct the later named and primitive statements independently of the replay."""
    ds = ('v', 'ds', DECLS)
    build = ('c', NEW, HOIST)
    start = ('c', FROM, _fun(DECLS, NUM, INDEX, INDEX))
    rhs = _app(start, ds, numeral(0), ('c', 'NIL', INDEX))
    return (_all([ds], _eq(INDEX, _app(build, ds), rhs)),
            _eq(HOIST, build, ('l', ds, rhs)))


def check_kernel(before, after, declarations):
    """Additional checks on validated states, alongside normal extension and export checks."""
    require(before['constants'].get(OLD) == after['constants'].get(OLD) == ENV
            and NEW not in before['constants'] and after['constants'].get(NEW) == HOIST
            and after['constants'].get(FROM) == _fun(DECLS, NUM, INDEX, INDEX),
            'wrong earlier or later type')
    old = before['terms']['DEFINITION']
    current = after['terms']['DEFINITION']
    require(len(current) > len(old) > 0 and current[-len(old):] == old, 'prior definitions changed')

    def relevant(rows, name):
        return [r for r in rows if r['alpha'][1][2][:2] == ('c', name)]

    require(len(relevant(current, OLD)) == len(relevant(old, OLD)) == 1
            and not relevant(old, NEW) and len(relevant(current, NEW)) == 1,
            'conflicting primitive registration')
    named, primitive = equations()
    theorem = _term(declarations[DECL], after['types'], after['constants'], 0)
    actual, = relevant(current, NEW)
    require(theorem['alpha'] == _alpha(named) and actual['alpha'] == _alpha(primitive)
            and actual['free_variables'] == 0, 'wrong hoist equation')
    return dict(old_head=OLD, new_head=NEW, declaration=DECL,
                named_sha256=theorem['sha256'], primitive_sha256=actual['sha256'])


def preview():
    pins = {}
    report = order.inspect(pins)
    require(report['registration_conflicts'] == {OLD: [74, 1364]}
            and report['affected_late_uses'] == list(FILES), 'changed scope')
    rows = order.root(pins)['ordered_units']
    # Check original providers too, including support files and ML lookups.
    for path in pins:
        if path.endswith('.ml'):
            require(NEW.encode() not in Path(path).read_bytes(), 'fresh name already used')
    hits, changes = {}, {}
    for row in rows:
        i, unit = row['order'], row['unit']
        raw = src.local(row['host_source']).read_bytes()
        count = IDENT.findall(raw.decode()).count(OLD)
        if count:
            hits[i] = count
        if i not in FILES:
            continue
        staged = stage(i, raw)
        require(row['host_source_sha256'] == FILES[i][2], 'wrong catalog identity')
        original = src.bindings(row, *src.source_text(raw, unit))
        transformed = src.bindings(row, *src.source_text(staged, unit))
        require(not original[2] and not transformed[2], 'unexpected datatype')
        for left, right in zip(original[:2], transformed[:2], strict=True):
            require(bindings(i, left) == right, 'staged observer differs from parsed source')
            for a, b in zip(left, right, strict=True):
                if a != b:
                    require(a['name'] not in changes, 'duplicate changed binding')
                    changes[a['name']] = [a['quotation_sha256'], b['quotation_sha256']]
    require(hits == {74: 4, 77: 3, 1364: 4, 1366: 3} and set(changes) == USES,
            'unexpected reference set')
    return dict(old=OLD, new=NEW, raw_occurrences=hits, files=FILES, changed_quotations=changes,
                semantic_report_sha256=order.hash_json(report), checked_inputs=len(pins),
                expected_equations=[sha256(serialize(t)).hexdigest() for t in equations()],
                source_only=True, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(preview(), indent=2))
