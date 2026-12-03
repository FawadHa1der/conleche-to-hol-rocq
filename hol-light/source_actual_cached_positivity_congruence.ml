(* Exact nested positivity execution at equal indexed reads. The
   recursive callback parameters are equal computations, not semantic
   assumptions. The independent walk budget, active-group stack, cached
   inference effects, field order and erased Prop guards remain literal. *)
open Con_leche;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_actual_cached_prefix_congruence;;
open Source_indexed_env;;
open Source_actual_cached_nest_machine;;
open Source_actual_cached_nest_roots;;
open Source_actual_cached_abs_sorts;;
open Source_actual_cached_block_positivity;;
let SOURCE_ACTUAL_CACHED_NEST_CTORS_CONGRUENCE = prove
 (`!cs fuel mode left right ctx rec prog hi us ds names holes nest.source_cachedReadEq left right ==>
   source_actualCachedNestCtors cs fuel mode left ctx rec prog hi us ds names holes nest=
    source_actualCachedNestCtors cs fuel mode right ctx rec prog hi us ds names holes nest`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CTORS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_FRAME_CONGRUENCE = prove
 (`!fuel mode left right ctx rec prog hi us ds np grp nest.source_cachedReadEq left right ==>
   source_actualCachedNestFrame fuel mode left ctx rec prog hi us ds np grp nest=
    source_actualCachedNestFrame fuel mode right ctx rec prog hi us ds np grp nest`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_FRAME;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CTORS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_CONT_NEW_CONGRUENCE = prove
 (`!fuel mode left right ctx rec prog kb n us ds np cty nest.source_cachedReadEq left right ==>
   source_actualCachedNestContNew fuel mode left ctx rec prog kb n us ds np cty nest=
    source_actualCachedNestContNew fuel mode right ctx rec prog kb n us ds np cty nest`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_NEW;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_FRAME_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_CONT_KEY_CONGRUENCE = prove
 (`!fuel mode left right ctx rec prog kb n us ds np cty nest.source_cachedReadEq left right ==>
   source_actualCachedNestContKey fuel mode left ctx rec prog kb n us ds np cty nest=
    source_actualCachedNestContKey fuel mode right ctx rec prog kb n us ds np cty nest`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_KEY;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CONT_NEW_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_CONT_CONGRUENCE = prove
 (`!fuel mode left right ctx rec prog kb n us args nest.source_cachedReadEq left right ==>
   source_actualCachedNestCont fuel mode left ctx rec prog kb n us args nest=
    source_actualCachedNestCont fuel mode right ctx rec prog kb n us args nest`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CONT_KEY_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE = prove
 (`!walkFuel checkFuel mode left right ctx prog dep kb e nest.source_cachedReadEq left right ==>
   source_actualCachedNestPos walkFuel checkFuel mode left ctx prog dep kb e nest=
    source_actualCachedNestPos walkFuel checkFuel mode right ctx prog dep kb e nest`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_POS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_actualCachedNestPos n checkFuel mode left=source_actualCachedNestPos n checkFuel mode right`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_POS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CONT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_ROOT_CONGRUENCE = prove
 (`!css fuel mode left right ctx holes nest.source_cachedReadEq left right ==>
   source_actualCachedNestRoot css fuel mode left ctx holes nest=
    source_actualCachedNestRoot css fuel mode right ctx holes nest`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n.source_actualCachedNestPos n fuel mode left=source_actualCachedNestPos n fuel mode right`
    ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_ROOT;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CTORS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_NEST_SEEDS_CONGRUENCE = prove
 (`!seeds fuel mode left right ctx nest.source_cachedReadEq left right ==>
   source_actualCachedNestSeeds seeds fuel mode left ctx nest=
    source_actualCachedNestSeeds seeds fuel mode right ctx nest`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n.source_actualCachedNestPos n fuel mode left=source_actualCachedNestPos n fuel mode right`
    ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_SEEDS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_CONT_KEY_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_ABS_SORTS_CONGRUENCE = prove
 (`!cs fuel mode left right ctx outs.source_cachedReadEq left right ==>
   source_actualCachedAbsSorts cs fuel mode left ctx outs=
    source_actualCachedAbsSorts cs fuel mode right ctx outs`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_CONGRUENCE = prove
 (`!css fuel mode left right ctx oss.source_cachedReadEq left right ==>
   source_actualCachedAbsSortsAll css fuel mode left ctx oss=
    source_actualCachedAbsSortsAll css fuel mode right ctx oss`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_ABS_SORTS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_CONGRUENCE = prove
 (`!fuel mode left right p cvs css.source_cachedReadEq left right ==>
   source_actualCachedBlockPositivity fuel mode left p cvs css=
    source_actualCachedBlockPositivity fuel mode right p cvs css`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_indexedFind left=source_indexedFind right`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;SOURCE_ACTUAL_CACHED_NEST_ROOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_CONGRUENCE]);;
let source_actual_cached_positivity_congruence_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_CTORS_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_CTORS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_FRAME_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_FRAME_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_CONT_NEW_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_CONT_NEW_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_CONT_KEY_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_CONT_KEY_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_CONT_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_CONT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_POS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_ROOT_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_ROOT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_NEST_SEEDS_CONGRUENCE",SOURCE_ACTUAL_CACHED_NEST_SEEDS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_ABS_SORTS_CONGRUENCE",SOURCE_ACTUAL_CACHED_ABS_SORTS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_CONGRUENCE",SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED POSITIVITY CONGRUENCE VERIFIED] %s\n%!" name)source_actual_cached_positivity_congruence_theorems;;
