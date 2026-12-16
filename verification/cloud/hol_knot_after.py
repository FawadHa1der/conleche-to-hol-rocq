"""Appendable source selection, monitors and record checks after row 166.

This is a building block for an authenticated replay, without a runner or
acceptance flag. Bind the exact predecessor, compiler artifacts, input digests,
log and adjacent terminal states as in hol_knot_extension before using it.
"""
import hashlib
import json
from pathlib import Path

import hol_knot_abbrevs as abbrevs
import hol_knot_after_render as render
import hol_knot_after_sources as sources
import hol_knot_audit
import hol_knot_types
from hol_stage2_linux_audit_v1 import require
import replay_hol_knot as knot
import replay_hol_stage3 as s3

TAG = 'PINS_'
AUDITOR = 'Native_pins_export_audit'
TERMINAL = 'Native_pins_end'
# Append to the predecessor's entire protocol filter before comparing the
# replay prefix. Preserve both event families in the new record stream.
PROTOCOL = (TAG, 'HABS_')


def extension(prior, inputs, last=197):
    require(167 <= last <= 567, 'outside source plan after row 166')
    for module in (abbrevs, sources, render, hol_knot_audit, hol_knot_types, knot, s3):
        path = Path(module.__file__).resolve()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(inputs.setdefault(str(path), digest) == digest, 'conflicting checker pin ' + str(path))
    own = Path(__file__).resolve()
    digest = hashlib.sha256(own.read_bytes()).hexdigest()
    require(inputs.setdefault(str(own), digest) == digest, 'conflicting segment pin')
    plan = sources.select(167, last, prior, inputs)
    files, opens, units = {}, {}, []
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        units.append(name)
        files[name.lower() + '.ml'] = sources.read(sources.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    units.extend([AUDITOR, TERMINAL])
    require(not set(units).intersection(prior) and len(set(units)) == len(units),
            'duplicate segment unit')
    files[AUDITOR.lower() + '.ml'] = render.render(plan, TAG)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "PINS_END"\n'
    return plan, files, units, opens


def continuation(units):
    """Append returned bytes to the exact prior bootstrap in memory."""
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'pins')
    require(control.count('emit_state "TERMINAL"') == control.count('@@LOADS@@') == 1,
            'unexpected continuation skeleton')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "PINS"')
    return abbrevs.instrument(control, TAG).replace('@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def audit_records(old, new, plan, records, prior, units):
    """Use on the authenticated records after PINS_BEGIN and before emit_state."""
    require(units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR, TERMINAL],
            'wrong unit sequence for pins')
    records, summary = abbrevs.audit(records, old, new, units, plan, TAG)
    records, parsed = render.verify_pin_parse(records, new, plan, TAG)
    report = knot.audit_records(old, new, plan, records, prior, units, AUDITOR, TERMINAL, TAG)
    report['abbreviations'] = summary
    report['pin_parse'] = parsed
    return report


def preview(build, last):
    """Check a candidate segment against the *planned* registry through 166."""
    import hol_knot_extension as earlier
    from check_hol_stage3_delta import source_bindings

    (_, _, staged, inputs, _, _, linked, loaded, previous, log, _) = earlier.prepare(build, 166)
    require(log is None, 'unexpected live predecessor')
    plan, files, units, opens = extension(linked + loaded + previous, inputs, last)
    require(not set(files) & set(staged), 'file collision')
    source_bindings(knot.CLOUD.parents[1] / 'hol-light', plan)
    control = continuation(units)
    require(b'@@' not in control and b'@@' not in files[AUDITOR.lower() + '.ml'],
            'unresolved template')
    return dict(first=167, last=last, sources=len(plan['ordered_sources']),
                exports=len(plan['expected_exact_exports']),
                declarations=len(plan['expected_exact_declaration_bindings']),
                types=len(plan['expected_type_bindings']), witnesses=len(plan['expected_type_witnesses']),
                abbreviations=len(plan['expected_abbreviations']), inputs=len(inputs),
                units=len(units), camlp5_sources=len(opens),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                auditor_sha256=hashlib.sha256(files[AUDITOR.lower() + '.ml']).hexdigest(),
                preview_only=True, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--last', type=int, default=197)
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    print(json.dumps(preview(Path('/workspace/.proof-native/hol-after-preview'), args.last), indent=2))
