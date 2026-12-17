"""Verify the source extension from row 356 through the stored LFP data.

The driver must authenticate and reproduce all previous results through 355.
Retain every earlier observation, including the original operation equations
and reversible type maps. Only new observations enter the LFP delta audit.
"""
import hashlib
from io import BytesIO
import json
from pathlib import Path

from check_hol_stage3_delta import source_bindings
import hol_knot_after as pins
import hol_knot_extension as ext
import hol_knot_nat_segment as nat
import hol_knot_post_pins as post
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, checked_bytes, prefix_digest, require
import replay_hol_stage3 as s3


TAG = 'LFP_'
AUDITOR = 'Native_lfp_export_audit'
TERMINAL = 'Native_lfp_end'
PROTOCOL = (TAG, 'HABS_')
FIRST = 356
DEFAULT_LAST = 567
FIRST_UNIT = 'Source_resolution_pullback'
DATUM = 'source_lfp_datum'
WITNESSES = ['Source_stored_lfp_data.source_lfp_datum' + s for s in ('_INDUCT', '_RECURSION')]
REVIEW = CLOUD / 'evidence' / 'hol-rows-287-355-v1' / 'component-review.json'
REVIEW_SHA = 'cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba'
CHECKERS = {
    REVIEW: REVIEW_SHA,
    CLOUD / 'hol_knot_nat_segment.py': '02bbd5cb49122f09ec54d79f9a4d62958cfad4c70eadd951a82ef0d880a8ba68',
    CLOUD / 'hol_knot_nat_ops.py': 'd6c957dc93afd12bab46d5f0008066dee6530a4897269f6b75bbd1178b8a8805',
    CLOUD / 'hol_knot_post_pins.py': 'e4657aec7988b5c63fbceb318f616b285f9fe0cd6ab8dca04f3c0c8776dcf4cb',
    CLOUD / 'hol_knot_after.py': 'dedea6b777d85f2fe7813a7b1b548620f0412e59e018c5ec5f2857dfb584cf3c',
    CLOUD / 'hol_knot_after_sources.py': '5e89ee13fe5e62710c2a8e994838b464164afac555fda3cfdd0f2f4e6221e18c',
    CLOUD / 'hol_knot_abbrevs.py': '6205173c406787020c6f4ca5cef18baf00e52d391717e093ccf46600b79de681',
    CLOUD / 'hol_knot_types.py': 'ea4d2b60c27ab5425014e1e44798e550675d1e8c1af9d947804b77885dd7788c',
    CLOUD / 'hol_knot_audit.py': 'f2190094cb82e251c0efa89eb5e70e277758e27c8632d2004c49061b46e57c1a',
    CLOUD / 'hol_knot_extension.py': 'd0d3ce20c49fa1c2805443daaaf0118ef6aaf0e8fb86639a822080b11ade0216',
    CLOUD / 'replay_hol_knot.py': '96bfc7c73558b54f12b7c3d1a7df8a322728259e4311b3bf50c8eb5670f82a42',
    CLOUD / 'replay_hol_stage3.py': 'b0b9697ebee5a8ad02cb60acbb01bb59d553d95cfc5c3e74ec1d8eadc19d9db7',
    CLOUD / 'check_hol_stage3_delta.py': '6dd3f186ad88e25398ebf28d4cad9022a7e49c6514720c19e64c097d73ad8e5e',
}


def _sources(plan):
    last, rows = plan['last'], plan['ordered_sources']
    require(type(last) is int and plan['first'] == FIRST and FIRST <= last <= DEFAULT_LAST
            and [r['order'] for r in rows] == list(range(FIRST, last + 1))
            and rows[0]['unit'] == FIRST_UNIT
            and not plan['expected_abbreviations']
            and all(d['kind'] in ('new_definition', 'new_recursive_definition')
                    for d in plan['expected_exact_declaration_bindings']),
            'unexpected LFP source range or registration')
    types = plan['expected_type_bindings']
    require([d['name'] for d in types] == ([DATUM] if last >= 534 else [])
            and plan['expected_type_witnesses'] == (WITNESSES if last >= 534 else []),
            'unexpected LFP type or witnesses')
    if types:
        datum, = types
        require(datum['unit'] == rows[534 - FIRST]['unit'] == 'Source_stored_lfp_data'
                and datum['arity'] == 0 and datum['witnesses'] == WITNESSES
                and hashlib.sha256(datum['quotation'].encode()).hexdigest() == datum['quotation_sha256']
                == 'f10c137a3cba89da0eecdc5c2059d64cb68d8d8ea46645b49b0e9d345dbe09e8',
                'wrong LFP datatype')
    return [r['unit'] for r in rows]


def render(plan):
    """Retag only protocol writes. Preserve every verbatim source table."""
    _sources(plan)
    observer = pins.render.render(plan, pins.TAG)
    start, end = b'Printf.printf "PINS_', b'print_endline "PINS_COMPLETE"'
    require(observer.count(start) == 4 and observer.count(end) == 1
            and b'PINS_PIN_PARSE' not in observer, 'unexpected LFP observer')
    return observer.replace(start, b'Printf.printf "LFP_').replace(end, b'print_endline "LFP_COMPLETE"')


def extension(prior, inputs, last=DEFAULT_LAST):
    require(type(last) is int and FIRST <= last <= DEFAULT_LAST, 'wrong LFP range')
    require(prior[-2:] == [nat.AUDITOR, nat.TERMINAL], 'missing row 355 controls')
    ext.bind(inputs, CHECKERS)
    nat.ops.bind(inputs)
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    plan = pins.sources.select(FIRST, last, prior, inputs)
    source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    units = _sources(plan) + [AUDITOR, TERMINAL]
    require(len({u.lower() for u in prior + units}) == len(prior + units), 'duplicate LFP unit')
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        files[name.lower() + '.ml'] = pins.sources.read(
            pins.sources.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "LFP_END"\n'
    return plan, files, units, opens


def continuation(units):
    require(units and units[0] == FIRST_UNIT and units[-2:] == [AUDITOR, TERMINAL]
            and len(set(units)) == len(units), 'wrong LFP controls')
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'lfp')
    require(control.count('emit_state "TERMINAL"') == control.count('@@LOADS@@') == 1,
            'unexpected continuation skeleton')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "LFP"')
    return pins.abbrevs.instrument(control, TAG).replace(
        '@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def audit_records(old, new, plan, records, prior, units):
    require(prior[-2:] == [nat.AUDITOR, nat.TERMINAL]
            and units == _sources(plan) + [AUDITOR, TERMINAL], 'wrong LFP unit order')
    rows, summary = pins.abbrevs.audit(records, old, new, units, plan, TAG)
    rows, parsed = pins.render.verify_pin_parse(rows, new, plan, TAG)
    require(parsed is None, 'unexpected pin constructor parse')
    report = knot.audit_records(old, new, plan, rows, prior, units, AUDITOR, TERMINAL, TAG)
    report['abbreviations'] = summary
    return report


def _operations(records, state):
    """Check the two unchanged equations, raw reparses and both type bijections."""
    catalog = pins.sources
    rows = json.loads(checked_bytes(catalog.PLAN, catalog.base.PLAN_SHA256))['ordered_units']
    prior = {r['unit'] for r in rows[:286]} | set(rows[286]['dependency_units'])
    plan = catalog.select(287, 287, prior)
    ordinary, maps = nat.ops.verify(records, state, plan)
    require(len(ordinary) == 2 and records[1::2] == ordinary, 'wrong operation sequence')
    review = json.loads(checked_bytes(REVIEW, REVIEW_SHA))
    observed = [dict(name=m['name'], mapping=m['mapping'],
                     raw_sha256=hashlib.sha256(knot.terms.unhex(m['raw'])).hexdigest()) for m in maps]
    require(observed == review['multi_types'], 'changed operation type maps or reparses')


def _events(stream):
    """Check framing and retain every audit family across all earlier stages."""
    prefixes = ext.PROTOCOL + pins.PROTOCOL + post.PROTOCOL + nat.PROTOCOL + (TAG,)
    snapshot = False
    for raw in stream:
        text = raw.decode()
        require(text.endswith('\n') and text.splitlines() == [text[:-1]]
                and not any(s in text for s in ('\r', '\x00', 'Fatal error:', 'Exception:',
                                                'Error in included file')), 'incomplete or failed replay')
        text = text[:-1]
        if snapshot:
            require(text.startswith('CLOUD_STAGE2_STATE_') or text == 'LFP_BEGIN',
                    'trailing or interrupted terminal snapshot')
        if text.startswith('CLOUD_STAGE2_STATE_'):
            snapshot = text.split('\t', 2)[1:2] in (['NAT'], ['LFP'])
        elif text == 'LFP_BEGIN':
            snapshot = False
        if text.startswith(prefixes):
            yield text


def _read(previous, actual):
    """Compare all prior observations in lockstep before decoding the new delta."""
    current = _events(actual)
    old_lines, operations = [], []
    boundaries = 0
    for line in _events(previous):
        require(not line.startswith(TAG) and next(current, None) == line,
                'predecessor observations changed')
        if line == 'NAT_BEGIN':
            boundaries += 1
        if line.startswith('NAT_MULTI_PARSE') or len(operations) % 2:
            operations.append(line.split('\t'))
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == ['NAT']:
            old_lines.append(line)
        elif old_lines:
            raise ValueError('trailing predecessor events')
    require(boundaries == 1 and old_lines and next(current, None) == 'LFP_BEGIN',
            'missing LFP boundary')
    old = knot.final_state(old_lines, 'NAT')
    del old_lines
    _operations(operations, old)
    rows, final = [], []
    for line in current:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != 'LFP_BEGIN', 'misplaced LFP event')
            rows.append(line.split('\t'))
    require(final, 'missing final LFP snapshot')
    return old, knot.final_state(final, 'LFP'), rows


def records(previous, actual):
    return _read(BytesIO(previous.encode()), BytesIO(actual.encode()))


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [nat.AUDITOR, nat.TERMINAL],
            'missing row 355 replay')
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    return audit_records(old, new, plan, rows, linked + loaded, units)
