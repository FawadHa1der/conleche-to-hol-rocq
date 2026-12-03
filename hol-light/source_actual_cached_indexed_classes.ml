(* FEnv-based class checking for actual frozen workers. These are
   separate corrected operations; the prior canonical serial definitions
   remain immutable and are related only at actual canonical indices. *)
open Con_leche;;
open Source_indexed_class_readers;;
open Source_actual_cached_classes;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_control;;
let SOURCE_ACTUAL_CACHED_INDEXED_CLASS_MAJORS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p ctors params.source_actualCachedIndexedClassMajors [] fuel mode fe p ctors params=source_cachedPure []) /\
  (!key keys fuel mode fe p ctors params.source_actualCachedIndexedClassMajors(CONS key keys)fuel mode fe p ctors params=
   source_cachedBind(source_cachedLift(source_indexedTargetMajorOf fep ctors params params
    (mkAppN(EConst(source_classInd key)(source_classLevels key))(source_classArgs key))))(\m.
   source_cachedBind(source_actualCachedMajorPins fuel mode fe(source_bs_nP p)m)(\unused.
   source_cachedBind(source_actualCachedIndexedClassMajors keys fuel mode fe p ctors params)(\ms.
    source_cachedPure(CONS m ms)))))`;;
let SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK_CLASSES = new_definition
 `source_actualCachedIndexedCheckBlockClasses fuel mode fe p params ctors=
  source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceFormerTelescope
    (source_classRead(source_bs_nP p)(source_indexedClassNPcOf p fe)(source_bs_recs p))))(\rd.
  source_cachedBind(source_cachedLift(source_resultMapM(source_classKeyOf(source_bs_nP p)params)(source_classes rd)))(\keys.
  source_cachedBind(source_actualCachedIndexedClassMajors keys fuel mode fe p ctors params)(\ms.
  source_cachedBind(source_cachedLift(source_guard
    (ALL(\t.LENGTH(FILTER(\m.source_majorMember m=SOME t)ms)=1)(list_of_seq I(source_blockK p)))
    SourceInvalid SourceNonValidOccurrence))(\unused.source_cachedPure(rd,ms)))))`;;
let SOURCE_ACTUAL_CACHED_PIN_TYS_CONGRUENCE = prove
 (`!xs fuel mode left right d.source_cachedReadEq left right ==>
   source_actualCachedPinTys xs fuel mode left d=source_actualCachedPinTys xs fuel mode right d`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_PIN_TYS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_MAJOR_PINS_CONGRUENCE = prove
 (`!fuel mode left right rp m.source_cachedReadEq left right ==>
   source_actualCachedMajorPins fuel mode left rp m=source_actualCachedMajorPins fuel mode right rp m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_MAJOR_PINS;SOURCE_ACTUAL_CACHED_PIN_TYS_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CONGRUENCE = prove
 (`!keys fuel mode left right p ctors params.source_cachedReadEq left right ==>
   source_actualCachedIndexedClassMajors keys fuel mode left p ctors params=
    source_actualCachedIndexedClassMajors keys fuel mode right p ctors params`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]
    SOURCE_INDEXED_CLASS_READERS_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];STRIP_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CLASS_MAJORS;SOURCE_ACTUAL_CACHED_MAJOR_PINS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CONGRUENCE = prove
 (`!fuel mode left right p params ctors.source_cachedReadEq left right ==>
   source_actualCachedIndexedCheckBlockClasses fuel mode left p params ctors=
    source_actualCachedIndexedCheckBlockClasses fuel mode right p params ctors`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`left:source_indexed_env`;`right:source_indexed_env`]
    SOURCE_INDEXED_CLASS_READERS_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];source_cached_congr_keep] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK_CLASSES;
    SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CANONICAL = prove
 (`!keys fuel mode before p ctors params.
   source_actualCachedIndexedClassMajors keys fuel mode(source_indexedMake before)p ctors params=
    source_actualCachedClassMajors keys fuel mode(source_indexedMake before)p ctors params`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CLASS_MAJORS;
    SOURCE_ACTUAL_CACHED_CLASS_MAJORS;SOURCE_INDEXED_MAKE_ENV;SOURCE_INDEXED_CLASS_READERS_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL = prove
 (`!fuel mode before p params ctors.
   source_actualCachedIndexedCheckBlockClasses fuel mode(source_indexedMake before)p params ctors=
    source_actualCachedCheckBlockClasses fuel mode(source_indexedMake before)p params ctors`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_CHECK_BLOCK_CLASSES;SOURCE_ACTUAL_CACHED_CHECK_BLOCK_CLASSES;
    SOURCE_INDEXED_MAKE_ENV;SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CANONICAL;
    REWRITE_RULE[GSYM FUN_EQ_THM]SOURCE_INDEXED_CLASS_READERS_CANONICAL]);;
let source_actual_cached_indexed_classes_theorems=[
 "SOURCE_ACTUAL_CACHED_PIN_TYS_CONGRUENCE",SOURCE_ACTUAL_CACHED_PIN_TYS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_MAJOR_PINS_CONGRUENCE",SOURCE_ACTUAL_CACHED_MAJOR_PINS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CONGRUENCE",SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CONGRUENCE",SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_MAJORS_CANONICAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL",SOURCE_ACTUAL_CACHED_INDEXED_CLASSES_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDEXED CLASSES VERIFIED] %s\n%!" name)source_actual_cached_indexed_classes_theorems;;

