"""Audit the natural-operation segment immediately following row 286.

The runner authenticates the reviewed row 286 replay, its predecessors, and
the complete object and receipt chain. This module selects sources, renders
the new observer, and checks the actual ordered protocol and registry delta.
"""
from io import BytesIO
import json
from pathlib import Path

from check_hol_stage3_delta import source_bindings
import hol_knot_after as pins
import hol_knot_extension as ext
import hol_knot_nat_ops as ops
import hol_knot_post_pins as post
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, prefix_digest, require
import replay_hol_stage3 as s3


TAG = 'NAT_'
AUDITOR = 'Native_nat_export_audit'
TERMINAL = 'Native_nat_end'
PROTOCOL = (TAG, 'HABS_')
FIRST = 287
DEFAULT_LAST = 355


def _sources(plan):
    last = plan['last']
    rows = plan['ordered_sources']
    require(type(last) is int and plan['first'] == FIRST and FIRST <= last <= DEFAULT_LAST
            and [r['order'] for r in rows] == list(range(FIRST, last + 1))
            and not plan['expected_type_bindings'] and not plan['expected_type_witnesses']
            and not plan['expected_abbreviations']
            and all(d['kind'] == 'new_definition' for d in plan['expected_exact_declaration_bindings']),
            'unexpected natural segment source range or registration')
    return [r['unit'] for r in rows]


def render(plan):
    _sources(plan)
    return ops.render(plan, TAG)


def extension(prior, inputs, last=DEFAULT_LAST):
    require(type(last) is int and FIRST <= last <= DEFAULT_LAST, 'wrong natural segment range')
    require(prior[-2:] == [post.AUDITOR, post.TERMINAL], 'missing row 286 controls')
    ops.bind(inputs)
    for module in (post, pins, pins.abbrevs, pins.sources, pins.hol_knot_audit,
                   pins.hol_knot_types, ext, knot, s3):
        path = Path(module.__file__).resolve()
        ext.bind(inputs, {path: sha(path)})
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    plan = pins.sources.select(FIRST, last, prior, inputs)
    source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    units = _sources(plan) + [AUDITOR, TERMINAL]
    require(len({u.lower() for u in prior + units}) == len(prior + units),
            'duplicate natural segment unit')
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        files[name.lower() + '.ml'] = pins.sources.read(
            pins.sources.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "NAT_END"\n'
    return plan, files, units, opens


def continuation(units):
    require(units and units[0] == ops.UNIT and units[-2:] == [AUDITOR, TERMINAL]
            and len(set(units)) == len(units), 'wrong natural segment controls')
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'nat')
    require(control.count('emit_state "TERMINAL"') == control.count('@@LOADS@@') == 1,
            'unexpected continuation skeleton')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "NAT"')
    return pins.abbrevs.instrument(control, TAG).replace(
        '@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def audit_records(old, new, plan, records, prior, units):
    require(prior[-2:] == [post.AUDITOR, post.TERMINAL]
            and units == _sources(plan) + [AUDITOR, TERMINAL], 'wrong natural segment unit order')
    rows, summary = pins.abbrevs.audit(records, old, new, units, plan, TAG)
    rows, parsed = pins.render.verify_pin_parse(rows, new, plan, TAG)
    require(parsed is None, 'unexpected pin constructor parse')
    rows, maps = ops.verify(rows, new, plan, TAG)
    report = knot.audit_records(old, new, plan, rows, prior, units, AUDITOR, TERMINAL, TAG)
    report['abbreviations'] = summary
    report['multi_types'] = maps
    return report


def _events(stream):
    """Check UTF-8 framing and retain every audit family across all earlier stages."""
    prefixes = ext.PROTOCOL + pins.PROTOCOL + post.PROTOCOL + (TAG,)
    snapshot = False
    for raw in stream:
        text = raw.decode()
        require(text.endswith('\n') and text.splitlines() == [text[:-1]]
                and not any(s in text for s in ('\r', '\x00', 'Fatal error:', 'Exception:',
                                                'Error in included file')), 'incomplete or failed replay')
        text = text[:-1]
        if snapshot:
            require(text.startswith('CLOUD_STAGE2_STATE_') or text == 'NAT_BEGIN',
                    'trailing or interrupted terminal snapshot')
        if text.startswith('CLOUD_STAGE2_STATE_'):
            snapshot = text.split('\t', 2)[1:2] in (['POST'], ['NAT'])
        elif text == 'NAT_BEGIN':
            snapshot = False
        if text.startswith(prefixes):
            yield text


def _read(previous, actual):
    """Stream prior observations in lockstep and decode both adjacent states."""
    current = _events(actual)
    old_lines = []
    boundaries = 0
    for line in _events(previous):
        require(not line.startswith(TAG) and next(current, None) == line,
                'predecessor observations changed')
        if line == 'POST_BEGIN':
            boundaries += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == ['POST']:
            old_lines.append(line)
        elif old_lines:
            raise ValueError('trailing predecessor events')
    require(boundaries == 1 and old_lines and next(current, None) == 'NAT_BEGIN',
            'missing natural segment boundary')
    old = knot.final_state(old_lines, 'POST')
    rows, final = [], []
    for line in current:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != 'NAT_BEGIN', 'misplaced natural segment event')
            rows.append(line.split('\t'))
    require(final, 'missing final natural segment snapshot')
    return old, knot.final_state(final, 'NAT'), rows


def records(previous, actual):
    return _read(BytesIO(previous.encode()), BytesIO(actual.encode()))


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [post.AUDITOR, post.TERMINAL],
            'missing row 286 replay')
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    return audit_records(old, new, plan, rows, linked + loaded, units)
