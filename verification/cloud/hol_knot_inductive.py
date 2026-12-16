"""Prepare and audit the relations segment after row 567. No compiler or HOL run.

Append to the authenticated earlier bootstrap. Retain all earlier log filters
plus PROTOCOL. The enclosing checker verifies the exact prefix, command inputs,
full adjacent states and staged source_bindings. This file grants no acceptance.
"""
import hashlib
import json
from pathlib import Path

import hol_knot_abbrevs as abbrevs
import hol_knot_inductive_audit as audit
import hol_knot_inductive_sources as sources
from hol_stage2_linux_audit_v1 import require
import replay_hol_knot as knot
import replay_hol_stage3 as s3

TAG = 'IRUN_'
AUDITOR = 'Native_irun_export_audit'
TERMINAL = 'Native_irun_end'
PROTOCOL = (TAG, 'HABS_')
ARITHMETIC = Path(__file__).resolve().with_name('hol_knot_install_arithmetic.ml')
ARITH_SHA = 'ec677bb9f50c812d85afe659649d1136ac9259bc66886dc4010ba74e612db81f'
ARITH = 'Hol_knot_install_arithmetic'
ARITH_ROWS = {1275, 1290, 1292, 1301, 1318, 1324, 1326, 1328, 1329, 1346}


def support(plan):
    return [ARITH] if any(plan['first'] <= i <= plan['last'] for i in ARITH_ROWS) else []


# Check each transition, including absence of any new triple on all other
# loads. Compare the particular three returned theorems to the named ML
# bindings below as well as the independent typed specifications.
REGISTRY = r'''
let previous_relations = ref !the_inductive_definitions
let observe_relations name =
  let prior = !previous_relations and current = !the_inductive_definitions in
  let encode th =
    if hyp th <> [] || frees (concl th) <> [] then failwith "open relation witness";
    Native_foundation_export_audit.native_export_hex
      (Native_foundation_export_audit.native_export_term (concl th)) in
  if List.mem name [@@RELATIONS@@] then (
    match current with
    | (r,i,c)::rest when rest == prior ->
      Printf.printf "IRUN_REGISTER\t%s\t%s\t%s\t%s\n%!" name (encode r) (encode i) (encode c)
    | _ -> failwith ("missing relation " ^ name))
  else if current != prior then failwith ("extra relation " ^ name);
  previous_relations := current
'''


def render(plan):
    """Emit all relation and datatype witnesses in pinned registration order."""
    sources.check_plan(plan)
    names = audit.names(plan)
    template = knot.render(dict(plan, expected_type_witnesses=names), 'NEXT_').decode()
    require(template.count('Printf.printf "NEXT_') == 4
            and template.count('print_endline "NEXT_COMPLETE"') == 1,
            'unexpected observer skeleton')
    template = (template.replace('Printf.printf "NEXT_', 'Printf.printf "IRUN_')
                .replace('print_endline "NEXT_COMPLETE"', 'print_endline "IRUN_COMPLETE"'))
    rules = []
    for row in plan['expected_inductive_bindings']:
        key = row['witnesses'][0]
        rules.append(f'  if name = "{key}" then check "RULES" name '
                     f'(recursive name "{row["head"]}" {json.dumps(row["quotation"])}) th;')
    anchor = '    if hyp th <> [] || frees (concl th) <> [] then failwith ("open type witness " ^ name);'
    require(template.count(anchor) == 1, 'changed witness code')
    return template.replace(anchor, '\n'.join(rules + [anchor])).encode()


def continuation(plan, units):
    """Emit the full abbreviation monitor and one relation observation per load."""
    control = s3.CONTINUE.replace('STAGE3_', TAG).replace('stage 3', 'installer')
    anchor = '    check_state ();'
    require(control.count('emit_state "TERMINAL"') == control.count(anchor)
            == control.count('@@LOADS@@') == 1, 'unexpected continuation template')
    control = control.replace('emit_state "TERMINAL"', 'emit_state "IRUN"')
    control = control.replace(anchor, anchor + '\n    observe_relations name;')
    names = ';'.join(json.dumps(r['unit']) for r in plan['expected_inductive_bindings'])
    control = REGISTRY.replace('@@RELATIONS@@', names) + abbrevs.instrument(control, TAG)
    return control.replace('@@LOADS@@', ';'.join(map(json.dumps, units))).encode()


def extension(prior, inputs, last=573, first=568):
    for module in (abbrevs, audit, sources, sources.base, audit.audit, audit.types, knot, s3):
        path = Path(module.__file__).resolve()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        require(inputs.setdefault(str(path), digest) == digest, 'conflicting checker ' + str(path))
    own = Path(__file__).resolve()
    digest = hashlib.sha256(own.read_bytes()).hexdigest()
    require(inputs.setdefault(str(own), digest) == digest, 'conflicting segment pin')
    plan = sources.select(first, last, prior, inputs)
    files, opens, units = {}, {}, support(plan)
    if ARITH in units:
        require(knot.ARITH_UNIT in prior, 'missing earlier arithmetic support')
        files[ARITH.lower() + '.ml'] = sources.base.read(ARITHMETIC, ARITH_SHA, inputs)
        opens[ARITH] = []
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        units.append(name)
        files[name.lower() + '.ml'] = sources.base.read(sources.base.local(src['path']), src['sha256'], inputs)
        vis = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(vis['candidate_additional_opens'])
        if row['order'] in ARITH_ROWS:
            opens[name].append(ARITH)
    units.extend([AUDITOR, TERMINAL])
    require(not set(units).intersection(prior) and len(set(units)) == len(units),
            'duplicate segment unit')
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "IRUN_END"\n'
    return plan, files, units, opens


def registry(records, plan, proofs):
    """Tie the new registry elements to the same named witnesses."""
    registrations = {r['unit']: r['witnesses'] for r in plan['expected_inductive_bindings']}
    for i, row in enumerate(records):
        if row[0] != TAG + 'LOADING' or row[1] not in registrations:
            continue
        unit = row[1]
        expected = [TAG + 'REGISTER', unit, *(proofs[k] for k in registrations.pop(unit))]
        require(i+1 < len(records) and records[i+1] == expected,
                'wrong registry witness for ' + unit)
    require(not registrations and sum(r[0] == TAG + 'REGISTER' for r in records)
            == len(plan['expected_inductive_bindings']), 'wrong registry event count')
    return [r for r in records if r[0] != TAG + 'REGISTER']


def audit_records(old, new, plan, records, prior, units):
    """Use after IRUN_BEGIN, through the last IRUN_UNITS, before emit_state."""
    sources.check_plan(plan)
    require(units == support(plan) + [r['unit'] for r in plan['ordered_sources']] + [AUDITOR, TERMINAL],
            'wrong relation unit sequence')
    records, abbr = abbrevs.audit(records, old, new, units, plan, TAG)
    records, proofs = audit.take_proofs(records, new, plan, TAG)
    records = registry(records, plan, proofs)
    reduced, subset, summary = audit.ordinary_view(old, new, plan, proofs)
    report = knot.audit_records(old, reduced, subset, records, prior, units, AUDITOR, TERMINAL, TAG)
    report.update(abbreviations=abbr, combined_registrations=summary, auxiliary_witnesses=proofs)
    return report


def preview(build, last):
    """Check the actual archived source bytes against the *planned* predecessor."""
    import hol_knot_extension as earlier
    import hol_knot_after as pins

    (_, _, staged, inputs, _, _, linked, loaded, previous, log, _) = earlier.prepare(build, 166)
    require(log is None, 'unexpected live predecessor')
    prior = linked + loaded + previous
    _, pin_files, pin_units, _ = pins.extension(prior, inputs, 567)
    plan, files, units, opens = extension(prior + pin_units, inputs, last)
    require(not set(files) & (set(staged) | set(pin_files)), 'file collision')
    sources.source_bindings(knot.CLOUD.parents[1] / 'hol-light', plan)
    control, auditor = continuation(plan, units), files[AUDITOR.lower() + '.ml']
    require(b'@@' not in control and b'@@' not in auditor, 'unresolved template')
    bindings = plan['expected_exact_declaration_bindings']
    return dict(first=568, last=last, sources=len(plan['ordered_sources']),
                exports=len(plan['expected_exact_exports']),
                direct=sum(d['kind'] == 'new_definition' for d in bindings),
                recursive=sum(d['kind'] == 'new_recursive_definition' for d in bindings),
                types=len(plan['expected_type_bindings']),
                inductive_relations=len(plan['expected_inductive_bindings']),
                witnesses=len(audit.names(plan)), inputs=len(inputs),
                units=len(units), camlp5_sources=len(opens),
                continuation_sha256=hashlib.sha256(control).hexdigest(),
                auditor_sha256=hashlib.sha256(auditor).hexdigest(),
                preview_only=True, proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--last', type=int, default=573)
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    print(json.dumps(preview(Path('/workspace/.proof-native/hol-irun-preview'), args.last), indent=2))
