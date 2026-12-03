(* Concrete native definition/opaque installation at twin indices.
   Certification reads the actual proposed-record overlay, while the
   memoized core captures the original index. The record is pushed last. *)
open Con_leche;;
open Source_actual_cached_native_definition;;
open Source_actual_cached_reduce_pin;;
open Source_actual_cached_decl_congruence;;
open Source_actual_cached_native_congruence;;
open Source_indexed_native_congruence;;
open Source_cached_relational_push;;
open Source_cached_core_congruence;;
open Source_indexed_worker_twins;;
open Source_indexed_env;;
open Source_cached_calls;;
let source_actual_native_twin_inputs =
 SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
  [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
 SUBGOAL_THEN
  `!ci n.source_indexedFind(source_indexedOverlayWith left[ci])n=
     source_indexedFind(source_indexedOverlayWith right[ci])n`
  ASSUME_TAC THENL
  [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_TWIN_OVERLAY_READ_EQ];ALL_TAC];;
let SOURCE_ACTUAL_CACHED_NATIVE_DEFN_TWINS = prove
 (`!fuel mode exclusive key pins left right cv value hint.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedCheckNativeDefn fuel mode exclusive key pins left cv value hint)
    (source_actualCachedCheckNativeDefn fuel mode exclusive key pins right cv value hint)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN source_actual_native_twin_inputs THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_DEFN;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_VALUE_RECORD_CONGRUENCE;SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_WF_PIN_CONGRUENCE] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_REL_THROW] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_PUSH]);;
let SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_TWINS = prove
 (`!fuel mode exclusive key left right cv value.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedCheckNativeOpaque fuel mode exclusive key left cv value)
    (source_actualCachedCheckNativeOpaque fuel mode exclusive key right cv value)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN source_actual_native_twin_inputs THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_OPAQUE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_VALUE_RECORD_CONGRUENCE;SOURCE_ACTUAL_CACHED_REDUCE_PIN_CONGRUENCE] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_REL_THROW] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_PUSH]);;
let source_actual_cached_native_twins_theorems=[
 "SOURCE_ACTUAL_CACHED_NATIVE_DEFN_TWINS",SOURCE_ACTUAL_CACHED_NATIVE_DEFN_TWINS;
 "SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_TWINS",SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_TWINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NATIVE TWINS VERIFIED] %s\n%!" name)source_actual_cached_native_twins_theorems;;
