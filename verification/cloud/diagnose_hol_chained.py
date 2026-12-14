#!/usr/bin/env python3
"""Dry-prepare or exercise the pure spine, cached loops or chained binders.

The optional --repair edits only tactic bodies in the isolated copy. Even
in isolation, derive fuel monotonicity and substitution from the actual
worker definitions. No result is a registration or completion audit.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tempfile

import diagnose_hol_cached_reads as reads
import diagnose_hol_knot_arithmetic as arithmetic
import diagnose_hol_memo_lanes as lanes
import hol_knot_sources as sources
import replay_hol_stage2 as stage2
from linux_job import exclusive_json, sha

# Inclusive source lines. In --case inst, omit everything except expression
# syntax and the replacement list algebra underlying all three simulations.
INST_TYPES = {
    'Con_leche': [(211, 214), (244, 249), (453, 467)],
    'Source_syntax': [(5, 26)],
    'Source_list_inst': [(4, 27)],
}
INST = {
    'Source_list_inst': [(28, 105)],
    'Source_bulk_instantiation': [(7, 65)],
}
KNOT = {
    'Source_inference': [(139, 140)],
    'Source_lambda': [(123, 126)],
    'Source_knot': [(27, 50)],
    'Source_success_refinement': [(6, 63)],
    'Source_refinement_inference': [(7, 84)],
    'Source_refinement_primitives': [(12, 63)],
    'Source_refinement_iota': [(9, 37)],
    'Source_refinement_major': [(11, 31)],
    'Source_refinement_normalization': [(11, 37)],
    'Source_refinement_certificates': [(10, 39)],
    'Source_refinement_equality': [(11, 77)],
    'Source_knot_fuel_monotone': [(13, 33)],
    'Source_fuel_run_composition': [(9, 13), (28, 38)],
}
SPINE = {
    'Source_declaration_checks': [(89, 92)],
    'Source_cached_bulk_mirrors': [(51, 69)],
    'Source_spine_chained_inference': [(21, 40), (46, 56), (63, 67), (78, 82),
                                      (92, 116), (131, 155)],
}
BINDERS = {
    'Source_cached_memo_lanes': [(15, 16), (41, 45)],
    'Source_knot_fuel_monotone': [(34, 40)],
    'Source_fuel_run_composition': [(51, 54)],
    'Source_abstract_range': [(5, 22), (33, 39)],
    'Source_cached_bulk_mirrors': [(10, 50), (70, 88)],
    'Source_cached_bulk_step_joins': [(14, 25), (78, 82)],
}
CACHED = {
    'Con_leche': [(385, 388)],
    'Level_compare': [(168, 170)],
    'Source_syntax': [(107, 108), (120, 123), (129, 148), (174, 185)],
    'Source_frame': [(5, 13)],
    'Source_io': [(12, 19)],
    'Source_io_app': [(13, 17)],
    'Source_bulk_inference_frames': [(12, 27)],
    'Source_cached_calls': [(8, 27), (31, 54)],
    'Source_cached_inference_operations': [(11, 15), (34, 42)],
    'Source_cached_inference_loops': [(33, 81)],
    'Source_cached_effect_simulation': [(12, 27)],
    'Source_cached_call_composition': [(14, 20), (38, 44)],
    'Source_cached_bulk_leaf_simulation': [(15, 113)],
    'Source_cached_bulk_mirror_fuel': [(9, 32), (39, 48)],
    'Source_cached_bulk_step_joins': [(26, 77), (83, 108)],
    'Source_cached_bulk_loop_simulation': [(13, 57)],
}
CHAINED = {'Source_binder_chained_inference': [(21, 132)]}
CASES = {
    'inst': [INST_TYPES, INST],
    'spine': [reads.STATE, reads.INVARIANT, INST, KNOT, SPINE],
    'cached': [reads.STATE, reads.INVARIANT, INST, KNOT, BINDERS, CACHED],
    'binder': [reads.STATE, reads.INVARIANT, INST, KNOT, BINDERS, CHAINED],
}
TARGETS = {
    'inst': ['SOURCE_INSTANTIATE_LIST_CONS', 'SOURCE_INSTANTIATE_LIST_SINGLE',
             'SOURCE_REVERSED_ACCUMULATOR_PUSH'],
    'spine': ['SOURCE_BULK_SPINE_UNCONS'],
    'cached': ['SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS', 'SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS'],
    'binder': ['SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN', 'SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN'],
}
OPEN = r"""open Hol_fast;;
open Hol_knot_arithmetic;;
(* As in hol_knot_audit.ml.in, allow one reversible renaming of a
   generated type variable. Keep all named type variables fixed. *)
let generated ty =
  let s = dest_vartype ty in
  String.length s > 1 && s.[0] = '?' &&
  String.for_all (fun c -> c >= '0' && c <= '9') (String.sub s 1 (String.length s - 1));;
let chained_check name parsed th =
  let actual = concl th in
  let tm = if aconv parsed actual then parsed else
    match List.filter generated (type_vars_in_term parsed),
          List.filter generated (type_vars_in_term actual) with
    | [src], [dst] when src <> dst ->
        let renamed = inst [dst,src] parsed in
        if not (aconv parsed (inst [src,dst] renamed) && aconv renamed actual)
        then failwith ("bad fresh type " ^ name);
        renamed
    | _ -> failwith ("unexpected conclusion " ^ name) in
  if hyp th <> [] || frees actual <> [] || frees tm <> [] || not (aconv tm actual)
  then failwith ("chained theorem mismatch " ^ name);
  Printf.printf "\nCHAINED_OK %s\n%!" name;;
"""

# Keep archived line numbers for slicing. The initial entries in each
# inverse list restore exactly the proof bodies tested here. Row 103's
# earlier arithmetic fixes remain in force for both variants.
REVISED = {'Source_bulk_instantiation': 1, 'Source_refinement_equality': 1,
           'Source_spine_chained_inference': 2}

# The induction hypothesis is quantified over the *next* stack, context
# and state. Specialize it with the arguments of the observed recursive
# call before congruence or first-order search. Only the recursive call
# has a variable as its peel count in the successor branch.
SPECIALIZE = r"""(fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="@call" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;@record;
      `d:num`;List.nth args 3;List.nth args 4;List.nth args 5;List.nth args 6;
      @result])g)"""
CACHED_STEP = r"""  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `t:kexpr`(cases "kexpr")) THEN
  (fun g -> if can (source_cached_bulk_raw_constructor "@ctor") g then
   (FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_@kind_STEP_TRACE) THEN
    DISCH_THEN(X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
      (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_BULK_@singular_OPEN_FRAME) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame(d+k)tty` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env s2` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
    @specialize THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES]) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BULK_@kind_STEP_JOIN THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL;SOURCE_CACHED_WHNF_RUN_LOCAL])g
   else
    (RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_@kind]) THEN
     ASM_REWRITE_TAC[SOURCE_BULK_@kind_LOOP] THEN
     ASM_MESON_TAC[SOURCE_CACHED_@kind_LEAF_FROM_RECURSIVE_CALLS])g));;"""
BINDER_STEP = r"""  (fun g -> if can source_cached_bulk_step_match_tac g then
   (source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    @specialize THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;@rebuild]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_@singular] THEN
    ASM_MESON_TAC[SOURCE_KNOT_@singular_CHAINED_RUN;@sort SOURCE_FUEL_RUNS])g
   else ASM_MESON_TAC[SOURCE_BULK_@kind_LEAF_RUN;SOURCE_FUEL_RUNS]g));;"""


def repaired(proof, case, name):
    lam = '_LAMS_' in name
    if case == 'cached':
        anchor = '  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC'
        step = SPECIALIZE.replace('@call', 'source_cachedInferLams' if lam else 'source_cachedInferPis')
        step = step.replace('@record', '`r:source_cached_calls`')
        step = step.replace('@result', '`s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`')
        tail = CACHED_STEP.replace('@ctor', 'ELam' if lam else 'EForall')
    elif case == 'binder':
        anchor = '  TRY(ASM_MESON_TAC['
        step = SPECIALIZE.replace('@call', 'source_bulkLamsLoop' if lam else 'source_bulkPisLoop')
        step = step.replace('@record', '`fuel:num`').replace('@result', '`value:kexpr`')
        tail = BINDER_STEP.replace('@sort', '' if lam else 'SOURCE_WHNF_SORT_AT_TWO;')
        tail = tail.replace('@rebuild', 'SOURCE_LAMS_REBUILD_CHAINED_STEP' if lam else 'SOURCE_BULK_PIS_REBUILD')
    else:
        raise ValueError('no trial repair for ' + case)
    tail = tail.replace('@specialize', step).replace('@kind', 'LAMS' if lam else 'PIS')
    tail = tail.replace('@singular', 'LAM' if lam else 'PI')
    if proof.count(anchor) != 1 or '@' in tail:
        raise ValueError('unexpected tactic site in ' + name)
    return proof[:proof.index(anchor)] + tail


def trial(plan, pins, case, trace, repair):
    providers = sources.catalogs(json.loads(sources.read(sources.PLAN, sources.PLAN_SHA256, pins)), pins)
    rows = {r['unit'] for r in plan['ordered_sources']}
    exports = {(r['unit'], r['local_name']): r['quotation'] for r in plan['expected_exact_exports']}
    parts = [OPEN]
    if trace:
        parts.extend([arithmetic.TRACE, lanes.TRACE])
    names = []
    for section in CASES[case]:
        for unit, ranges in section.items():
            path, digest, _ = providers[unit]
            current, edits = sources.SOURCE_EDITS.get(unit, (digest, []))
            data = original = sources.read(path, current, pins)
            for revised, old, count in edits:
                if original.count(revised) != count:
                    raise ValueError('wrong inverse edit count for ' + unit)
                original = original.replace(revised, old)
            if hashlib.sha256(original).hexdigest() != digest:
                raise ValueError('wrong provider source for ' + unit)
            selected = edits[:REVISED.get(unit, 0)]
            for revised, old, count in selected:
                data = data.replace(revised, old)
            if unit == 'Source_refinement_inference':
                # Use the tactics of the checked stage 2 prefix, keeping each quotation.
                path = stage2.INFERENCE
                data = sources.read(path, stage2.PINS[path], pins)
                if sources.QUOTED.findall(data.decode()) != sources.QUOTED.findall(original.decode()):
                    raise ValueError('changed stage 2 inference theorem')
            lines = data.decode().splitlines(keepends=True)
            for start, end in ranges:
                chunk = ''.join(lines[start-1:end])
                if not chunk.startswith('let ') or not chunk.rstrip().endswith(';;'):
                    raise ValueError(f'incomplete slice {path.name} lines {start}-{end}')
                parts.append(f'(* {path.name} lines {start}-{end} *)')
                cursor = 0
                for match in sources.QUOTED.finditer(chunk):
                    name, form, quote = match.groups()
                    if not form.startswith('prove'):
                        continue
                    if name in names or (unit in rows and exports[unit, name] != quote):
                        raise ValueError('wrong archived theorem ' + name)
                    parts.append(chunk[cursor:match.start()])
                    cursor = chunk.index(';;', match.end()) + 2
                    proof = chunk[match.start():cursor]
                    if repair:
                        for revised, old, count in selected:
                            if old.decode() in proof:
                                if proof.count(old.decode()) != count:
                                    raise ValueError('unexpected tactic count for ' + name)
                                prefix = 'PRINT_GOAL_TAC THEN ' if trace and name == 'SOURCE_INSTANTIATE_LIST_CONS_BOUND' else ''
                                proof = proof.replace(old.decode(), prefix + revised.decode())
                        if case in ('cached', 'binder') and name in TARGETS[case]:
                            proof = repaired(proof, case, name)
                    line = start + chunk.count('\n', 0, match.start())
                    if trace:
                        parts.append(f'let () = print_endline "SOURCE {path.name}:{line}";;')
                        proof = lanes.instrument(proof, path.name, line)
                    if sources.QUOTED.findall(proof) != [match.groups()]:
                        raise ValueError('diagnostic changed a statement ' + name)
                    parts.append(f'let () = print_endline "CHAINED_TRY {name}";;')
                    parts.append(proof)
                    parts.append(f'let () = chained_check "{name}" `{quote}` {name};;')
                    names.append(name)
                parts.append(chunk[cursor:])
    if names[-len(TARGETS[case]):] != TARGETS[case]:
        raise ValueError('missing chained target')
    parts.append('let () = print_endline "CHAINED_END";;\n')
    script = '\n'.join(parts)
    plain = sources.LITERAL.sub(' ', script)
    bindings = sources.ml_names(plain)
    missing = set(re.findall(r'\bSOURCE_\w+', plain)) - set(bindings)
    if missing or any(count != 1 for count in bindings.values()):
        raise ValueError(f'missing {sorted(missing)} or duplicate bindings')
    return names, script.encode()


def prepare(root, case='spine', trace=False, repair=False):
    pins, helper, _ = arithmetic.prepare(root, False)
    for filename in (__file__, reads.__file__, lanes.__file__, sources.__file__, stage2.__file__):
        path = Path(filename).resolve()
        pins[str(path)] = sha(path)
    plan_path = root / 'hol-linux-knot-65-110-v2/knot-plan.json'
    plan = json.loads(sources.read(plan_path, pins[str(plan_path)], pins))
    names, script = trial(plan, pins, case, trace, repair)
    return names, pins, {'hol_knot_arithmetic': helper, 'diagnose': script}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', type=Path, default=sources.ROOT.parent / '.proof-native')
    parser.add_argument('--case', choices=CASES, default='spine')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--trace', action='store_true')
    parser.add_argument('--repair', action='store_true', help='try tactics for row 103 and the selected chain')
    args = parser.parse_args()
    root = args.proof_root.resolve(strict=True)
    repair = args.repair
    names, pins, units = prepare(root, args.case, args.trace, repair)
    print(f'Prepared {args.case}, {len(names)} statements including prerequisites. '
          f'Trial repair: {repair}', flush=True)
    if not args.execute:
        return
    directory = root / ('hol-chained-' + args.case + '-diagnostics')
    directory.mkdir(exist_ok=True)
    build = Path(tempfile.mkdtemp(dir=directory))
    print(build, flush=True)
    for name in ('home', 'tmp'):
        (build / name).mkdir()
    for name, data in units.items():
        path = build / (name + '.ml')
        path.write_bytes(data)
        pins[str(path)] = hashlib.sha256(data).hexdigest()
    exclusive_json(build / 'trial.json', dict(
        trace=args.trace, case=args.case, repair=repair, proofs=names,
        targets=TARGETS[args.case], source_ranges=CASES[args.case],
        trial_sha256=pins[str(build / 'diagnose.ml')], proof_acceptance=False,
        full_port_complete=False))
    lines = arithmetic.run_trial(root, build, pins, list(units))
    expected = [f'CHAINED_{tag} {name}' for name in names for tag in ('TRY', 'OK')]
    if [line for line in lines if line.startswith('CHAINED_')] != expected + ['CHAINED_END']:
        raise SystemExit('incomplete or out-of-order chained inference trace')
    print('Chained trial passed. Full knot replay remains required.')


if __name__ == '__main__':
    main()
