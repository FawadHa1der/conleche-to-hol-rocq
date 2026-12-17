"""Append contiguous mathematical sources after row 197.

The caller must authenticate both earlier replays and the complete row 197
result before passing its final log, registry, object pairs and bootstrap.
This module never invokes a compiler or issues a proof acceptance.
"""
from io import BytesIO
import json
from pathlib import Path

from check_hol_stage3_delta import source_bindings
import hol_knot_after as pins
import hol_knot_extension as ext
from linux_job import sha
import replay_hol_knot as knot
from replay_hol_stage2 import CLOUD, prefix_digest, require
import replay_hol_stage3 as s3


TAG = 'POST_'
AUDITOR = 'Native_post_export_audit'
TERMINAL = 'Native_post_end'
PROTOCOL = (TAG, 'HABS_')
FIRST = 198
DEFAULT_LAST = 286


def render(plan):
    """Reuse the checked arrays and four singleton export bindings verbatim."""
    require(plan['first'] == FIRST and FIRST <= plan['last'] <= 567, 'wrong post-pin range')
    observer = pins.render.render(plan, pins.TAG)
    start = b'Printf.printf "PINS_'
    end = b'print_endline "PINS_COMPLETE"'
    require(observer.count(start) == 4 and observer.count(end) == 1
            and b'PINS_PIN_PARSE' not in observer, 'unexpected post-pin observer')
    return observer.replace(start, b'Printf.printf "POST_').replace(end, b'print_endline "POST_COMPLETE"')


def extension(prior, inputs, last=DEFAULT_LAST):
    require(type(last) is int and FIRST <= last <= 567, 'wrong post-pin range')
    require(prior[-2:] == [pins.AUDITOR, pins.TERMINAL], 'missing row 197 terminal')
    for module in (pins, pins.abbrevs, pins.sources, pins.render,
                   pins.hol_knot_audit, pins.hol_knot_types, ext, knot, s3):
        path = Path(module.__file__).resolve()
        ext.bind(inputs, {path: sha(path)})
    ext.bind(inputs, {Path(__file__).resolve(): sha(__file__)})
    plan = pins.sources.select(FIRST, last, prior, inputs)
    source_bindings(CLOUD.parents[1] / 'hol-light', plan)
    files, units, opens = {}, [], {}
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        units.append(name)
        files[name.lower() + '.ml'] = pins.sources.read(
            pins.sources.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    units.extend([AUDITOR, TERMINAL])
    require(len(set(prior + units)) == len(prior + units)
            and len({name.lower() for name in prior + units}) == len(prior + units),
            'duplicate post-pin unit')
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "POST_END"\n'
    return plan, files, units, opens


def continuation(units):
    require(units[-2:] == [AUDITOR, TERMINAL] and len(set(units)) == len(units),
            'wrong post-pin controls')
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'post')
    require(control.count('emit_state "TERMINAL"') == control.count('@@LOADS@@') == 1,
            'unexpected continuation skeleton')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "POST"')
    return pins.abbrevs.instrument(control, TAG).replace(
        '@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def audit_records(old, new, plan, records, prior, units):
    require(plan['first'] == FIRST and FIRST <= plan['last'] <= 567
            and [row['order'] for row in plan['ordered_sources']] == list(range(FIRST, plan['last'] + 1))
            and prior[-2:] == [pins.AUDITOR, pins.TERMINAL]
            and units == [row['unit'] for row in plan['ordered_sources']] + [AUDITOR, TERMINAL],
            'wrong post-pin source sequence')
    rows, summary = pins.abbrevs.audit(records, old, new, units, plan, TAG)
    rows, parsed = pins.render.verify_pin_parse(rows, new, plan, TAG)
    require(parsed is None, 'unexpected pin parse after row 197')
    report = knot.audit_records(old, new, plan, rows, prior, units, AUDITOR, TERMINAL, TAG)
    report['abbreviations'] = summary
    return report


def _events(stream):
    """Skip tactic chatter while validating all bytes and terminal snapshot continuity."""
    prefixes = ext.PROTOCOL + pins.PROTOCOL + (TAG,)
    snapshot = False
    for line in stream:
        text = line.decode()
        require(text.endswith('\n') and text.splitlines() == [text[:-1]]
                and not any(s in text for s in ('\r', '\x00', 'Fatal error:', 'Exception:',
                                                'Error in included file')), 'incomplete or failed replay')
        text = text[:-1]
        if snapshot:
            require(text.startswith('CLOUD_STAGE2_STATE_') or text == 'POST_BEGIN',
                    'trailing or interrupted terminal snapshot')
        if text.startswith('CLOUD_STAGE2_STATE_'):
            snapshot = text.split('\t', 2)[1:2] in (['PINS'], ['POST'])
        elif text == 'POST_BEGIN':
            snapshot = False
        if text.startswith(prefixes):
            yield text


def _read(previous, actual):
    """Walk the complete prior protocol in lockstep without loading both raw logs."""
    current = _events(actual)
    old_lines = []
    boundaries = 0
    for line in _events(previous):
        require(not line.startswith(TAG) and next(current, None) == line,
                'predecessor observations changed')
        if line == 'PINS_BEGIN':
            boundaries += 1
        if line.startswith('CLOUD_STAGE2_STATE_') and line.split('\t', 2)[1:2] == ['PINS']:
            old_lines.append(line)
        elif old_lines:
            raise ValueError('trailing predecessor events')
    require(boundaries == 1 and old_lines and next(current, None) == 'POST_BEGIN',
            'missing post-pin boundary')
    old = knot.final_state(old_lines, 'PINS')
    rows, final = [], []
    for line in current:
        if line.startswith('CLOUD_STAGE2_STATE_'):
            final.append(line)
        else:
            require(not final and line != 'POST_BEGIN', 'misplaced post-pin event')
            rows.append(line.split('\t'))
    require(final, 'missing final post-pin snapshot')
    return old, knot.final_state(final, 'POST'), rows


def records(previous, actual):
    """Read UTF-8 protocol strings following the validated Linux prefix."""
    return _read(BytesIO(previous.encode()), BytesIO(actual.encode()))


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    require(prior_log is not None and loaded[-2:] == [pins.AUDITOR, pins.TERMINAL],
            'missing row 197 replay')
    with prior_log.open('rb') as before, log.open('rb') as after:
        require(prefix_digest(before) == prefix_digest(after) == prefix, 'changed HOL prefix')
        old, new, rows = _read(before, after)
    return audit_records(old, new, plan, rows, linked + loaded, units)
