(* Field bounds are properties of immutable stored data and their frozen
   interpretations; appending another checked datum preserves them. *)
open Con_leche;;
open Source_accepted_stored_field_bounds;;
let SOURCE_LFP_FIELD_BOUND_COVERAGE = new_definition
 `source_lfpFieldBoundCoverage S blocks <=> ALL(source_lfpFieldBounds S)blocks`;;
let SOURCE_LFP_FIELD_BOUND_COVERAGE_EMPTY = prove
 (`!S. source_lfpFieldBoundCoverage S []`,
  REWRITE_TAC[SOURCE_LFP_FIELD_BOUND_COVERAGE;ALL]);;
let SOURCE_LFP_FIELD_BOUND_COVERAGE_APPEND = prove
 (`!S blocks D. source_lfpFieldBoundCoverage S blocks /\ source_lfpFieldBounds S D ==>
   source_lfpFieldBoundCoverage S(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_FIELD_BOUND_COVERAGE;ALL_APPEND;ALL] THEN MESON_TAC[]);;
let SOURCE_LFP_FIELD_BOUND_COVERAGE_LOOKUP = prove
 (`!S blocks D. source_lfpFieldBoundCoverage S blocks /\ MEM D blocks ==>
   source_lfpFieldBounds S D`,
  REWRITE_TAC[SOURCE_LFP_FIELD_BOUND_COVERAGE;GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_stored_field_bounds_state_theorems=[
 "SOURCE_LFP_FIELD_BOUND_COVERAGE_EMPTY",SOURCE_LFP_FIELD_BOUND_COVERAGE_EMPTY;
 "SOURCE_LFP_FIELD_BOUND_COVERAGE_APPEND",SOURCE_LFP_FIELD_BOUND_COVERAGE_APPEND;
 "SOURCE_LFP_FIELD_BOUND_COVERAGE_LOOKUP",SOURCE_LFP_FIELD_BOUND_COVERAGE_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FIELD BOUNDS STATE VERIFIED] %s\n%!" name)source_stored_field_bounds_state_theorems;;
