"""Select and check the ordinary HOL declarations in knot rows 716–1001.

The runner authenticates the whole prefix (including the row 568 relation
and its three witnesses), both decoded snapshots, and the staged bindings.
Use all earlier log filters plus PROTOCOL. This module never launches HOL.
"""
import hashlib
from pathlib import Path

import check_hol_stage2_delta
import check_hol_stage3_delta
import hol_knot_after_sources
import hol_knot_inductive as irun
import hol_knot_inductive_sources as sources
import hol_stage2_fresh_types
import hol_stage2_inductives as typed
import hol_stage2_linux_audit_v1 as terms
from hol_stage2_linux_audit_v1 import require
import replay_hol_knot as knot


FIRST = 716
DEFAULT_LAST = 1001
TAG = 'DECODER_'
AUDITOR = 'Native_decoder_export_audit'
TERMINAL = 'Native_decoder_end'
PROTOCOL = (TAG, 'HABS_')


def _units(plan):
    last = plan['last']
    require(type(last) is int and plan['first'] == FIRST and FIRST <= last <= DEFAULT_LAST,
            'wrong decoder source range')
    sources.check_plan(plan)
    rows = plan['ordered_sources']
    require(rows[0]['unit'] == 'Source_union_rec'
            and (last != DEFAULT_LAST or rows[-1]['unit'] == 'Source_case3_caller_decoder')
            and not irun.support(plan) and not irun.audit.names(plan)
            and not plan['expected_inductive_bindings'] and not plan['expected_type_bindings']
            and not plan['expected_type_witnesses'] and not plan['expected_abbreviations']
            and all(d['kind'] in ('new_definition', 'new_recursive_definition')
                    for d in plan['expected_exact_declaration_bindings']),
            'unexpected decoder support or registration')
    return [r['unit'] for r in rows] + [AUDITOR, TERMINAL]


def _registry(prior, plan, units):
    require(prior[-2:] == [irun.AUDITOR, irun.TERMINAL]
            and {'Source_fueled_run', 'Source_recursor_value'} <= set(prior)
            and units == _units(plan)
            and len({u.lower() for u in prior + units}) == len(prior + units),
            'wrong decoder registry or control units')
    available = set(prior)
    visibility = plan['interface_plan']['source_visibility_candidates']
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = visibility[unit]
        require(not candidate['unresolved']
                and set(candidate['candidate_additional_opens']) <= set(row['dependency_units']) <= available,
                'missing decoder dependency for ' + unit)
        available.add(unit)


def render(plan):
    """Change only protocol writes, never the ML names or source quotations."""
    _units(plan)
    text = irun.render(plan)
    start, end = b'Printf.printf "IRUN_', b'print_endline "IRUN_COMPLETE"'
    require(text.count(start) == 4 and text.count(end) == 1,
            'unexpected decoder observer template')
    return text.replace(start, b'Printf.printf "DECODER_').replace(end, b'print_endline "DECODER_COMPLETE"')


def continuation(plan, units):
    """Retain the relation identity check and HABS on every load, including both controls."""
    require(units == _units(plan), 'wrong decoder load order')
    text = irun.continuation(plan, units)
    start, end = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(text.count(start) == 4 and text.count(end) == 1
            and text.count(b'if List.mem name [] then') == 1
            and text.count(b'check_state ();\n    observe_relations name;') == 1
            and text.count(b'checked_abbrevs name;') == 1,
            'unexpected decoder continuation template')
    return text.replace(start, b'Printf.printf "DECODER_').replace(end, b'emit_state "DECODER"')


def extension(prior, inputs, last=DEFAULT_LAST):
    require(type(last) is int and FIRST <= last <= DEFAULT_LAST, 'wrong decoder range')
    require(prior[-2:] == [irun.AUDITOR, irun.TERMINAL], 'missing row 715 controls')
    # Bind all reused source, observer and delta checkers even for a source-only
    # selection. The runner authenticates their versions through its predecessor.
    for module in (irun, irun.abbrevs, irun.audit, irun.audit.audit, irun.audit.types,
                   irun.s3, knot, sources, sources.base, hol_knot_after_sources, typed, terms,
                   hol_stage2_fresh_types, check_hol_stage2_delta, check_hol_stage3_delta):
        path = Path(module.__file__).resolve()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(inputs.setdefault(str(path), digest) == digest, 'conflicting checker ' + str(path))
    own = Path(__file__).resolve()
    digest = hashlib.sha256(own.read_bytes()).hexdigest()
    require(inputs.setdefault(str(own), digest) == digest, 'conflicting decoder segment pin')
    require(inputs.setdefault(str(knot.TEMPLATE), knot.PINS[knot.TEMPLATE]) == knot.PINS[knot.TEMPLATE],
            'conflicting observer template')
    plan = sources.select(FIRST, last, prior, inputs)
    sources.source_bindings(sources.base.ROOT / 'hol-light', plan)
    units = [row['unit'] for row in plan['ordered_sources']] + [AUDITOR, TERMINAL]
    _registry(prior, plan, units)
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        files[name.lower() + '.ml'] = sources.base.read(sources.base.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "DECODER_END"\n'
    return plan, files, units, opens


def _inherited(old):
    """The independently reconstructed least relation must still be present."""
    head = 'source_fueledRun'
    ty, body, _ = irun.audit.relation(568)
    equation = terms._alpha(typed._eq(ty, ('c', head, ty), body))
    found = [r for r in old['terms']['DEFINITION'] if r['alpha'][:2] == equation[:2]]
    require(old['constants'].get(head) == ty and len(found) == 1
            and found[0]['alpha'] == equation and found[0]['free_variables'] == 0,
            'missing or changed inherited source_fueledRun')


def audit_records(old, new, plan, rows, prior, units):
    """Check all rows after DECODER_BEGIN up to the final DECODER_UNITS.

    No auxiliary rows need removal. Run the ordinary checker on the entire
    kernel delta and every event other than the checked HABS snapshots. Its
    exact sequence rejects any extra REGISTER, RULES or WITNESS observation.
    """
    _registry(prior, plan, units)
    _inherited(old)
    records, summary = irun.abbrevs.audit(rows, old, new, units, plan, TAG)
    report = knot.audit_records(old, new, plan, records, prior, units, AUDITOR, TERMINAL, TAG)
    delta = report['registrations']
    n = len(plan['expected_exact_declaration_bindings'])
    require(not report['witnesses'] and not delta['new_types']
            and delta['new_constants'] == delta['new_definitions'] == n,
            'unaccounted decoder registration')
    report.update(abbreviations=summary, auxiliary_witnesses={},
                  combined_registrations=dict(new_constants=n, new_definitions=n,
                                              auxiliaries=[], types=[], relations=[]))
    return report
