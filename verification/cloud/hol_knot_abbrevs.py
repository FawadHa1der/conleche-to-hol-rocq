"""Exact HOL parser abbreviation audit for the source segments through 1350 and final targets.

Instrument the existing Dynlink continuation with instrument(). Include HABS_
in the surrounding protocol filter. Pass the raw ordered records through
audit() before knot.audit_records(). The caller must authenticate the trace,
retain the original LOADING/UNITS order checks, verify every declaration body
and compare the kernel state. Type abbreviations change the parser only.
"""
import hashlib
import re

from hol_stage2_inductives import _fun, _nested, _type
from hol_stage2_linux_audit_v1 import Decoder, require, unhex
from hol_knot_after_sources import PIN_SHA, PIN_UNIT

PACKET = 'source_pub_packet'
PACKET_TYPE = _nested('prod', _type('num'), _type('source_pub_result'), _type('bool'))
PIN = 'nat_pin_set'
OPS = ('div', 'mod', 'gcd', 'land', 'lor', 'xor', 'shiftLeft', 'shiftRight')
NUM, EXPR, NAME = map(_type, ('num', 'kexpr', 'kname'))
TOOLCHAIN = _type('list', NUM)
PROOFS = _type('list', EXPR)
TYPES = _type('list', _type('prod', NAME, EXPR))
# Independently derived from the 25 named pin projections. The eight triples
# and the outer product use the right-associative # of HOL's parse_pretype.
PIN_TYPE = _nested('prod', TOOLCHAIN, *([_nested('prod', EXPR, PROOFS, TYPES)] * 8))
# lists.ml and Source_actual_promise_protocol are the two prior registrations.
PRIOR = {
    'source_promise_payload': _type('prod', _type('list', _type('constant_info')),
                                    _type('list', _type('source_proj_table'))),
    'string': _type('list', _type('char')),
}
FIELDS = {'source_natPin_toolchain': TOOLCHAIN}
for op in OPS:
    for suffix, field in [('Pin', EXPR), ('Proofs', PROOFS), ('TypePins', TYPES)]:
        FIELDS['source_natPin_' + op + suffix] = field

# Compare parse_type to the registry value. Emit its structural encoding, never
# the pretty-printed abbreviation, which could conceal a changed expansion.
MONITOR = r'''
let checked_abbrevs phase =
  let hex = Native_foundation_export_audit.native_export_hex in
  let table = type_abbrevs () in
  List.iteri (fun i (name,ty) ->
    if parse_type name <> ty then failwith ("unresolved type abbreviation " ^ name);
    Printf.printf "HABS_ROW\t%s\t%d\t%s\t%s\n%!" phase i (hex name)
      (hex (Native_foundation_export_audit.native_export_type ty))) table;
  Printf.printf "HABS_END\t%s\t%d\n%!" phase (List.length table)
'''


def instrument(control, tag='NEXT_'):
    """Return bootstrap text with an initial snapshot and one after every load."""
    start = '  Printf.printf "' + tag + 'BEGIN\\n%!";'
    post = '    Printf.printf "' + tag + 'UNITS\\t'
    require(control.count(start) == control.count(post) == 1
            and 'HABS_' not in control and 'checked_abbrevs' not in control,
            'unexpected abbreviation monitor site')
    return (MONITOR + control.replace(start, start + '\n  checked_abbrevs "BEFORE";')
            .replace(post, '    checked_abbrevs name;\n' + post))


def _check_plan(plan):
    first, last = plan['first'], plan['last']
    require(65 <= first <= last <= 567 or 568 <= first <= last <= 1350
            or (first, last) == (1405, 1417),
            'outside abbreviation review')
    rows = plan['expected_abbreviations']
    changes = first <= 167 <= last
    require(len(rows) == int(changes), 'wrong number of abbreviation declarations')
    if changes:
        row, = rows
        require(row['name'] == PIN and row['unit'] == PIN_UNIT and row['order'] == 167
                and row['quotation_sha256'] == PIN_SHA
                and hashlib.sha256(row['quotation'].encode()).hexdigest() == PIN_SHA,
                'unexpected abbreviation declaration')
    return changes


def constructor_scheme(fields):
    """Polymorphic mkNatPinSet has the toolchain first, then three groups of 8."""
    require(len(fields) == 25 and len(set(fields)) == 25
            and all(t[0] == 'var' and re.fullmatch(r'\?[0-9]+', t[1]) for t in fields),
            'expected 25 distinct generated type variables')
    blocks = [_nested('prod', fields[i], fields[i + 8], fields[i + 16]) for i in range(1, 9)]
    return _fun(*fields, _nested('prod', fields[0], *blocks))


def constructor_fields(schema):
    fields = []
    current = schema
    for _ in range(25):
        require(current[:2] == ('con', 'fun'), 'short pin constructor domain')
        field, current = current[2]
        fields.append(field)
    require(constructor_scheme(fields) == schema, 'changed pin constructor product layout')
    return fields


def check_accessors(state):
    constants = state['constants']
    constructor_fields(constants['source_mkNatPinSet'])
    for name, field in FIELDS.items():
        require(constants.get(name) == _fun(PIN_TYPE, field), 'wrong pin projection ' + name)
    for suffix, field in [('DeclPin', EXPR), ('CertProofs', PROOFS), ('TypePins', TYPES)]:
        name = 'source_divMod' + suffix
        require(constants.get(name) == _fun(PIN_TYPE, NAME, field), 'wrong pin selector ' + name)


def audit(records, old, new, units, plan, tag='NEXT_'):
    """Check all HABS records, retaining the surrounding stream for audit_records.

    Input starts immediately after TAG_BEGIN. The original terminal snapshot
    and LOADING/UNITS records are still mandatory in the enclosing checker.
    """
    changed = _check_plan(plan)
    require(units.count(PIN_UNIT) == int(changed) and len(set(units)) == len(units),
            'wrong abbreviation unit sequence')
    require(PIN not in old['types'] and PIN not in new['types'],
            'parser abbreviation unexpectedly registered as kernel type')
    table = dict(PRIOR)
    if plan['first'] == 1405:
        require(PACKET not in old['types'] and PACKET not in new['types'],
                'publication abbreviation registered as kernel type')
        table[PACKET] = PACKET_TYPE
    if plan['first'] > 167:
        table[PIN] = PIN_TYPE
        check_accessors(old)
    if plan['last'] >= 167:
        check_accessors(new)
    offset = 0

    def snapshot(phase, state):
        nonlocal offset
        for i, (key, ty) in enumerate(sorted(table.items())):
            require(offset < len(records), 'missing abbreviation snapshot')
            row = records[offset]
            require(len(row) == 5 and row[:4] == ['HABS_ROW', phase, str(i), key.encode().hex()],
                    'wrong abbreviation sequence for ' + phase)
            decoder = Decoder(unhex(row[4]), state['types'])
            require(decoder.ty() == ty, 'wrong abbreviation expansion for ' + key)
            decoder.finish()
            offset += 1
        require(offset < len(records) and records[offset] == ['HABS_END', phase, str(len(table))],
                'wrong abbreviation snapshot end ' + phase)
        offset += 1

    snapshot('BEFORE', old)
    retained = []
    for unit in units:
        require(offset < len(records) and records[offset] == [tag + 'LOADING', unit],
                'missing load before abbreviation snapshot')
        retained.append(records[offset])
        offset += 1
        while offset < len(records) and not records[offset][0].startswith('HABS_'):
            require(records[offset][0] not in (tag + 'UNITS', tag + 'LOADING'),
                    'missing abbreviation snapshot for ' + unit)
            retained.append(records[offset])
            offset += 1
        if unit == PIN_UNIT:
            table[PIN] = PIN_TYPE
        snapshot(unit, new)
        require(offset < len(records) and records[offset][:2] == [tag + 'UNITS', unit],
                'missing registry after abbreviation snapshot')
        retained.append(records[offset])
        offset += 1
    require(offset == len(records), 'extra abbreviation events')
    return retained, dict(snapshots=1 + len(units), added=[PIN] if changed else [],
                          final_names=sorted(table), full_port_complete=False)
