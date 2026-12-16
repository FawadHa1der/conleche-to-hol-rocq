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
# Exercise the full application induction as well as the uncons lemma.
APPLICATION = {
    'Source_inference': [(141, 143)],
    'Source_declaration_checks': [(89, 92)],
    'Source_cached_bulk_mirrors': [(51, 69)],
    'Source_cached_bulk_mirror_fuel': [(33, 38)],
    'Source_spine_chained_inference': [(21, 165)],
}
BINDERS = {
    'Source_cached_memo_lanes': [(15, 16), (41, 45)],
    'Source_knot_fuel_monotone': [(34, 40)],
    'Source_fuel_run_composition': [(51, 54)],
    'Source_abstract_range': [(5, 22), (33, 39)],
    'Source_cached_bulk_mirrors': [(10, 50), (70, 88)],
    'Source_cached_bulk_step_joins': [(14, 25), (78, 82)],
}
# All five local call proofs in row 95, including the sort and defeq paths.
CALLS = {
    'Source_syntax': [(107, 108)],
    'Source_inference': [(139, 139)],
    'Source_lambda': [(123, 126)],
    'Source_fuel_run_composition': [(12, 13)],
    'Source_cached_memo_lanes': [(15, 16), (41, 45)],
    'Source_cached_calls': [(8, 27), (31, 54)],
    'Source_cached_inference_operations': [(20, 28), (49, 59)],
    'Source_cached_effect_simulation': [(12, 27)],
    'Source_cached_call_composition': [(14, 51)],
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
# Row 106 through the original application, under the same full/IO grade.
# The row 102 helper uses its earlier line numbers after rolling back the two joins.
SPINE_RUN = {
    'Con_leche': [(385, 388), (742, 744), (771, 775)],
    'Level_compare': [(168, 170)],
    'Source_syntax': [(107, 108), (129, 148), (174, 185)],
    'Source_io': [(12, 14), (20, 23)],
    'Source_io_app': [(13, 17)],
    'Source_nat_reduction': [(19, 21)],
    'Source_bulk_inference_frames': [(28, 34)],
    'Source_fuel_run_composition': [(25, 27)],
    'Source_cached_memo_lanes': [(15, 16), (41, 45)],
    'Source_cached_calls': [(8, 27), (31, 54)],
    'Source_cached_inference_operations': [(11, 13), (20, 23), (29, 31), (34, 38), (43, 48)],
    'Source_cached_inference_loops': [(9, 32), (82, 86)],
    'Source_cached_effect_simulation': [(12, 27)],
    'Source_cached_call_composition': [(14, 20), (31, 37)],
    'Source_cached_bulk_step_joins': [(14, 25), (78, 82)],
}
SPINE_BODIES = {
    'Con_leche': [(636, 639)],
    'Source_knot': [(55, 57)],
    'Source_nest_syntax': [(7, 9)],
    'Source_nest_context': [(12, 13)],
    'Source_table_records': [(9, 28)],
    'Source_indexed_env': [(17, 25), (40, 41), (85, 92)],
    'Source_cached_constant_reads': [(12, 15), (24, 32)],
    'Source_abstract_range': [(5, 22)],
    'Source_cached_inference_operations': [(14, 19), (24, 28), (32, 33)],
    'Source_cached_inference_loops': [(33, 81)],
    'Source_indexed_literal_guards': [(7, 19)],
    'Source_cached_calls': [(28, 30), (59, 67)],
    'Source_cached_effect_simulation': [(53, 63)],
    'Source_cached_inference_body': [(13, 103)],
}
# The grade is full or infer-only. Replay both local calls under its actual definition.
GRADE = {
    'Source_spine_chained_inference': [(21, 23)],
    'Source_cached_spine_simulation': [(33, 49)],
}
# The archived lines follow both leaf proofs and need two abstraction facts.
INITIAL = {
    'Source_abstract_range': [(23, 32)],
    'Source_binder_chained_inference': [(133, 156)],
}
BINDER_PREREQS = {
    'Source_knot_fuel_monotone': [(34, 40)],
    'Source_fuel_run_composition': [(51, 54)],
    'Source_abstract_range': [(33, 39)],
    'Source_cached_bulk_mirrors': [(10, 50), (70, 88)],
    'Source_cached_inference_operations': [(39, 42), (49, 59)],
    'Source_syntax': [(120, 123)],
    'Source_frame': [(5, 13)],
    'Source_io': [(15, 19)],
    'Source_bulk_inference_frames': [(12, 27)],
    'Source_cached_call_composition': [(38, 44)],
    'Source_cached_bulk_leaf_simulation': [(15, 113)],
    'Source_cached_bulk_mirror_fuel': [(9, 32), (39, 48)],
    'Source_cached_bulk_step_joins': [(26, 77), (83, 108)],
    'Source_cached_bulk_loop_simulation': [(13, 57)],
}
BODY_CHAIN = [
    reads.STATE, reads.INVARIANT, INST, KNOT, APPLICATION, SPINE_RUN, SPINE_BODIES,
    {'Source_cached_spine_simulation': [(28, 210)]},
    BINDER_PREREQS, CHAINED, INITIAL, {'Source_cached_binder_simulation': [(23, 116)]},
]
INFER_PREREQS = {
    'Source_cached_call_composition': [(21, 30), (45, 51)],
    'Source_knot_fuel_monotone': [(41, 55)],
    'Source_fuel_run_composition': [(55, 64)],
    'Source_io_let': [(13, 17)],
    'Source_projection': [(11, 13)],
    'Source_cached_inference_simulation': [(30, 95)],
}
INFER_LEAVES = {
    'Source_cached_constant_reads': [(52, 67)],
    'Source_cached_constant_effects': [(11, 18)],
    'Source_cached_constant_backing': [(9, 28), (45, 67)],
    'Source_cached_inference_body': [(104, 119)],
    'Source_indexed_literal_guards': [(24, 31)],
}
INFER_DISPATCH = {
    'Source_cached_constant_effects': [(49, 56)],
    'Source_cached_leaf_refinement': [(27, 103)],
    'Source_cached_inference_simulation': [(96, 254)],
}
SPLIT = {
    'Con_leche': reads.STATE['Con_leche'],
    'Source_block_constructors': [(10, 12)],
    'Source_table_records': [(7, 10), (33, 38), (42, 43), (61, 63)],
    'Source_table_flatten': [(6, 12)],
    'Source_split_view': [(8, 51)],
}
# Extend the same split-view chain with the actual readers. Supply all
# definitions in the class environment, including the outside-major path.
INDEXED = {
    'Con_leche': [(229, 229), (636, 639), (691, 692), (702, 706), (716, 717), (746, 768)],
    'Level_compare': [(5, 81)],
    'Source_syntax': [(5, 15), (38, 59), (93, 103)],
    'Source_inference': [(15, 33)],
    'Source_declaration_checks': [(12, 14)],
    'Source_block_shape': [(6, 8), (12, 20), (23, 24), (35, 38), (41, 42), (45, 46),
                           (59, 59), (61, 65), (75, 88)],
    'Source_block_telescope': [(7, 11)],
    'Source_list_inst': [(4, 6)],
    'Source_canon': [(21, 24)],
    'Source_quick': [(9, 11)],
    'Source_nest_records': [(29, 30), (39, 40), (53, 54)],
    'Source_nest_syntax': [(7, 13), (18, 32)],
    'Source_nest_context': [(12, 23)],
    'Source_table_records': [(11, 32), (39, 41), (44, 49), (64, 66)],
    'Source_indexed_env': [(9, 65), (85, 96)],
    'Source_indexed_worker_twins': [(95, 97)],
    'Source_class_records': [(5, 6)],
    'Source_target_major': [(14, 41)],
    'Source_class_targets': [(37, 39)],
    'Source_indexed_lookup_v2': [(12, 120)],
    'Source_indexed_class_readers': [(14, 91)],
}
# Additional row 86--94 statements outside the inference and memo trials.
# Uniformity and new-result frame proofs still require the structural replay.
EFFECTS = {
    'Source_lambda': [(123, 126)],
    'Source_cached_calls': [(8, 27), (36, 54)],
    'Source_fuel_run_composition': [(9, 50)],
    'Source_cached_effect_simulation': [(12, 16), (28, 52)],
    'Source_cached_memo_lanes': [(15, 40)],
    'Source_cached_memo_wrappers': [(14, 49)],
    'Source_cached_control': [(8, 9), (37, 51), (95, 109)],
    'Source_cached_invariant': [(50, 52)],
    'Source_cached_eager_invariant': [(7, 48)],
}
EFFECT_TAIL = {
    'Con_leche': [(636, 639)],
    'Source_nest_syntax': [(7, 9)],
    'Source_nest_context': [(12, 13)],
    'Source_table_records': [(9, 28)],
    'Source_indexed_env': [(17, 25), (40, 41), (85, 92)],
    'Source_inference': [(139, 139)],
    'Source_abstract_range': [(5, 22)],
    'Source_cached_inference_operations': [(11, 33), (39, 42)],
    'Source_cached_inference_loops': [(9, 102)],
    'Source_cached_constant_reads': [(12, 32), (115, 122)],
    'Source_declaration_checks': [(31, 56)],
    'Source_indexed_literal_guards': [(7, 35)],
    'Source_cached_inference_body': [(13, 84), (120, 122)],
}
FRAME_TAIL = {
    'Level_compare': [(168, 170)],
    'Source_syntax': [(38, 81), (106, 108), (116, 118), (146, 148)],
    'Source_frame': [(22, 35), (46, 52)],
    'Source_abstract_range': [(5, 39)],
    'Source_bulk_instantiation': [(66, 73)],
    'Source_bulk_inference_frames': [(35, 65)],
}
CASES = {
    'frames': [INST_TYPES, INST, FRAME_TAIL],
    'effects': [reads.STATE, reads.INVARIANT, EFFECTS, EFFECT_TAIL],
    'indexed': [SPLIT, INDEXED],
    'split': [SPLIT],
    'body': BODY_CHAIN,
    'lets': BODY_CHAIN + [INFER_PREREQS],
    'dispatch': BODY_CHAIN + [INFER_PREREQS, INFER_LEAVES, INFER_DISPATCH],
    'grade': [reads.STATE, reads.INVARIANT, CALLS, GRADE],
    'initial': [reads.STATE, reads.INVARIANT, INST, KNOT, BINDERS, CHAINED, INITIAL],
    'spine_run': [reads.STATE, reads.INVARIANT, INST, KNOT, APPLICATION, SPINE_RUN, SPINE_BODIES,
                  {'Source_cached_spine_simulation': [(28, 210)]}],
    'calls': [reads.STATE, reads.INVARIANT, CALLS],
    'inst': [INST_TYPES, INST],
    'application': [reads.STATE, reads.INVARIANT, INST, KNOT, APPLICATION],
    'spine': [reads.STATE, reads.INVARIANT, INST, KNOT, SPINE],
    'cached': [reads.STATE, reads.INVARIANT, INST, KNOT, BINDERS, CACHED],
    'binder': [reads.STATE, reads.INVARIANT, INST, KNOT, BINDERS, CHAINED],
}
TARGETS = {
    'frames': ['SOURCE_BULK_PI_STEP', 'SOURCE_ABSTRACT_RANGE_SCOPED',
               'SOURCE_ABSTRACT_RANGE_BOUND', 'SOURCE_ABSTRACT_RANGE_LEAVES',
               'SOURCE_BULK_LEAF_CLOSE_FRAME'],
    'effects': ['SOURCE_CACHED_SPINE_EMPTY', 'SOURCE_CACHED_LAMS_EXHAUSTED',
                'SOURCE_CACHED_PIS_EXHAUSTED', 'SOURCE_CACHED_PIS_OUT_STATE',
                'SOURCE_CACHED_LAMS_OUT_STATE', 'SOURCE_CACHED_READ_UPDATES_RESIDUE',
                'SOURCE_INDEXED_NAT_SUPPORTED_EQ', 'SOURCE_INDEXED_STR_SUPPORTED_EQ',
                'SOURCE_INDEXED_UNRESOLVED_KIND_EQ', 'SOURCE_CACHED_INFER_SORT_RUN'],
    'indexed': [
        'SOURCE_INDEX_READ_BUILD_FULL',
        'SOURCE_INDEX_DROP_ABSENT',
        'SOURCE_INDEX_NAME_ABSENT',
        'SOURCE_INDEX_READ_BUILD_PREFIX',
        'SOURCE_INDEXED_MAKE_FIND',
        'SOURCE_INDEXED_RESTRICT_FIND',
        'SOURCE_INDEX_TABLE_BUILD_FIND',
        'SOURCE_INDEXED_MAKE_TABLE',
        'SOURCE_INDEX_FILTER_TABLE',
        'SOURCE_INDEXED_RESTRICT_TABLE',
        'SOURCE_INDEXED_RESTRICT_PROJ',
        'SOURCE_INDEXED_PREFIX_EXACT',
        'SOURCE_INDEXED_CLASS_READERS_REFINEMENT',
        'SOURCE_INDEXED_CLASS_READERS_CONGRUENCE',
        'SOURCE_INDEXED_CLASS_READERS_CANONICAL',
        'SOURCE_INDEXED_FROZEN_CLASS_READER_COUNTEREXAMPLE',
    ],
    'split': ['SOURCE_SPLIT_DROP_ZERO', 'SOURCE_SPLIT_DROP_PREFIX', 'SOURCE_SPLIT_FILTER_TRUE', 'SOURCE_SPLIT_FILTER_FALSE', 'SOURCE_SPLIT_PREFIX_CONSTANTS', 'SOURCE_SPLIT_PREFIX_EXACT', 'SOURCE_SPLIT_VIEW_FIND'],
    'dispatch': ['SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN', 'SOURCE_CACHED_IO_LAM_BODY_RUN', 'SOURCE_CACHED_IO_LET_BODY_RUN', 'SOURCE_CACHED_IO_PI_BODY_RUN', 'SOURCE_CACHED_FULL_INFERENCE_BODY', 'SOURCE_CACHED_IO_INFERENCE_BODY'],
    'body': ['SOURCE_CACHED_LAM_BODY_TRACE', 'SOURCE_CACHED_PI_BODY_TRACE', 'SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN', 'SOURCE_CACHED_PI_ORIGINAL_BODY_RUN'],
    'lets': ['SOURCE_FUEL_RUNS_FIVE', 'SOURCE_CACHED_LET_BODY_TRACE', 'SOURCE_CACHED_LET_ORIGINAL_BODY_RUN'],
    'grade': ['SOURCE_CACHED_GRADE_INFER_RUN', 'SOURCE_CACHED_GRADE_WHNF_RUN'],
    'initial': ['SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY', 'SOURCE_BULK_PIS_INITIAL_CHAINED_BODY'],
    'spine_run': ['SOURCE_CACHED_GRADE_INFER_RUN', 'SOURCE_CACHED_GRADE_WHNF_RUN',
                  'SOURCE_CACHED_SPINE_ARGUMENT_RUN', 'SOURCE_CACHED_SPINE_TRACE',
                  'SOURCE_GRADE_SPINE_PI_JOIN', 'SOURCE_GRADE_SPINE_NORMALIZED_JOIN',
                  'SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS', 'SOURCE_CACHED_APPLICATION_ORIGINAL_RUN',
                  'SOURCE_CACHED_APPLICATION_FULL_BODY_RUN', 'SOURCE_CACHED_APPLICATION_IO_BODY_RUN'],
    'calls': ['SOURCE_CACHED_INFER_CALL_SIM', 'SOURCE_CACHED_SORT_CALL_SIM',
              'SOURCE_CACHED_DEFEQ_ARG_SIM', 'SOURCE_CACHED_INFER_RUN_LOCAL',
              'SOURCE_CACHED_SORT_RUN_LOCAL'],
    'inst': ['SOURCE_INSTANTIATE_LIST_CONS', 'SOURCE_INSTANTIATE_LIST_SINGLE',
             'SOURCE_REVERSED_ACCUMULATOR_PUSH'],
    'application': ['SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN'],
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
REVISED = {
    'Source_bulk_instantiation': 1,
    'Source_refinement_equality': 1,
    'Source_spine_chained_inference': 3,
    'Source_binder_chained_inference': 5,
    'Source_cached_call_composition': 3,
    'Source_cached_bulk_leaf_simulation': 2,
    'Source_cached_bulk_step_joins': 2,
    'Source_cached_bulk_loop_simulation': 2,
    'Source_cached_spine_simulation': 7,
    'Source_cached_effect_simulation': 1,
    'Source_cached_binder_simulation': 2,
    'Source_cached_inference_simulation': 8,
    'Source_split_view': 1,
    'Source_indexed_lookup_v2': 6,
    'Source_indexed_class_readers': 2,
    'Source_fuel_run_composition': 1,
    'Source_cached_memo_wrappers': 2,
    'Source_cached_inference_loops': 1,
    'Source_bulk_inference_frames': 2,
}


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
            for revised, old, _ in selected:
                data = data.replace(revised, old)
            if unit == 'Source_cached_control' and case == 'effects':
                path = stage2.CLOUD / 'source_cached_control.ml'
                data = sources.read(path, stage2.PINS[path], pins)
                if sources.QUOTED.findall(data.decode()) != sources.QUOTED.findall(original.decode()):
                    raise ValueError('changed stage 2 cached control theorem')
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
                        for revised, old, _ in selected:
                            if old.decode() in proof:
                                # A shared tactic can occur in two different proofs.
                                if proof.count(old.decode()) != 1:
                                    raise ValueError('unexpected tactic count for ' + name)
                                prefix = 'PRINT_GOAL_TAC THEN ' if trace and name == 'SOURCE_INSTANTIATE_LIST_CONS_BOUND' else ''
                                proof = proof.replace(old.decode(), prefix + revised.decode())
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
