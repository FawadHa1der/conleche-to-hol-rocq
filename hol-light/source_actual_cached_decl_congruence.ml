(* Exact common declaration computations at indices with equal reads.
   Every equality is between full StateT functions, including failures.
   The knot's fuel and eager mode remain the actual supplied values. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_cached_index_congruence;;
open Source_actual_cached_inductive_dispatch;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
let SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE = prove
 (`!fuel mode exclusive key left right cv.source_cachedReadEq left right ==>
   source_actualCachedCheckConstant fuel mode exclusive key left cv=
    source_actualCachedCheckConstant fuel mode exclusive key right cv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_actualCachedKnot fuel mode left=source_actualCachedKnot fuel mode right /\
    source_cachedInstallHeader exclusive key left cv=source_cachedInstallHeader exclusive key right cv`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_CACHED_HEADER_CONGRUENCE]];
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_CONSTANT]]);;
let SOURCE_ACTUAL_CACHED_VALUE_CONGRUENCE = prove
 (`!fuel mode exclusive key left right cv value.source_cachedReadEq left right ==>
   source_actualCachedCheckValue fuel mode exclusive key left cv value=
    source_actualCachedCheckValue fuel mode exclusive key right cv value`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_actualCachedKnot fuel mode left=source_actualCachedKnot fuel mode right /\
    source_cachedInstallValue exclusive key left cv value=source_cachedInstallValue exclusive key right cv value`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE];
      REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_CACHED_VALUE_CONGRUENCE]];
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_VALUE]]);;
let SOURCE_ACTUAL_CACHED_VALUE_RECORD_CONGRUENCE = prove
 (`!fuel mode exclusive key left right cv value.source_cachedReadEq left right ==>
   (!hint.source_actualCachedCheckDefnCI fuel mode exclusive key left cv value hint=
     source_actualCachedCheckDefnCI fuel mode exclusive key right cv value hint) /\
   source_actualCachedCheckOpaqueCI fuel mode exclusive key left cv value=
     source_actualCachedCheckOpaqueCI fuel mode exclusive key right cv value`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_CHECK_DEFN_CI;SOURCE_ACTUAL_CACHED_CHECK_OPAQUE_CI;
    SOURCE_ACTUAL_CACHED_VALUE_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS_CONGRUENCE = prove
 (`!block fuel mode exclusive key left right.source_cachedReadEq left right ==>
   source_actualCachedShapelessFormers block fuel mode exclusive key left=
    source_actualCachedShapelessFormers block fuel mode exclusive key right`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_info`(cases "constant_info")) THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SHAPELESS_CONGRUENCE = prove
 (`!fuel mode exclusive key left right block.source_cachedReadEq left right ==>
   source_actualCachedShapeless fuel mode exclusive key left block=
    source_actualCachedShapeless fuel mode exclusive key right block`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_SHAPELESS;SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS_CONGRUENCE]);;
let source_actual_cached_decl_congruence_theorems=[
 "SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE",SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_VALUE_CONGRUENCE",SOURCE_ACTUAL_CACHED_VALUE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_VALUE_RECORD_CONGRUENCE",SOURCE_ACTUAL_CACHED_VALUE_RECORD_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS_CONGRUENCE",SOURCE_ACTUAL_CACHED_SHAPELESS_FORMERS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SHAPELESS_CONGRUENCE",SOURCE_ACTUAL_CACHED_SHAPELESS_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED DECL CONGRUENCE VERIFIED] %s\n%!" name)source_actual_cached_decl_congruence_theorems;;
