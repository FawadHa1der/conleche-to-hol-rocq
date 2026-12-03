(* The literal generated-recursion computation depends on indexed reads,
   including the temporary reverse-order bare-recursor overlay. Twin's
   concrete Below property is used only to justify that overlay's reads. *)
open Con_leche;;
open Source_actual_cached_gen_rec;;
open Source_actual_cached_rule_overlay;;
open Source_actual_cached_generated_congruence;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_indexed_native_congruence;;
open Source_indexed_worker_twins;;
open Source_indexed_env;;
let SOURCE_INDEXED_CLASS_FORMER_CONGRUENCE = prove
 (`!left right cvs.source_cachedReadEq left right ==>
   source_indexedClassFormerTy left cvs=source_indexedClassFormerTy right cvs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n.source_indexedFind left n=source_indexedFind right n`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CLASS_FORMER_TY]);;
let SOURCE_INDEXED_CLASS_OVERLAY_READ_EQ = prove
 (`!left right p ms gens classes.source_indexedTwin left right ==>
   source_cachedReadEq(source_indexedClassFeROverlay p ms gens classes left)
    (source_indexedClassFeROverlay p ms gens classes right)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_CLASS_FER_OVERLAY;SOURCE_INDEXED_TWIN_OVERLAY_READ_EQ]);;
let SOURCE_ACTUAL_CACHED_RULE_TAIL_TWINS = prove
 (`!fuel mode exclusive key left right p g gens classes.source_indexedTwin left right ==>
   source_actualCachedRuleTail fuel mode exclusive key left p g gens classes=
    source_actualCachedRuleTail fuel mode exclusive key right p g gens classes`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE;SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_RULE_TAIL;LET_DEF;LET_END_DEF;
    SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK_CONGRUENCE;SOURCE_INDEXED_CLASS_OVERLAY_READ_EQ]);;
let SOURCE_ACTUAL_CACHED_GEN_REC_TWINS = prove
 (`!fuel mode exclusive key left right p nested params tbl rd ms cvs block.
   source_indexedTwin left right ==>
   source_actualCachedGenRecCheck fuel mode exclusive key left p nested params tbl rd ms cvs block=
    source_actualCachedGenRecCheck fuel mode exclusive key right p nested params tbl rd ms cvs block`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE;SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_GEN_REC_CHECK;LET_DEF;LET_END_DEF;
    SOURCE_ACTUAL_CACHED_CLASS_STREAM_RECS_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_CLASSES_NFS_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_CLASSES_CTORS_CONGRUENCE;
    SOURCE_INDEXED_CLASS_FORMER_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_CLASS_REC_TYS_OK_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_RULE_TAIL_TWINS]);;
let source_actual_cached_generator_twins_theorems=[
 "SOURCE_INDEXED_CLASS_FORMER_CONGRUENCE",SOURCE_INDEXED_CLASS_FORMER_CONGRUENCE;
 "SOURCE_INDEXED_CLASS_OVERLAY_READ_EQ",SOURCE_INDEXED_CLASS_OVERLAY_READ_EQ;
 "SOURCE_ACTUAL_CACHED_RULE_TAIL_TWINS",SOURCE_ACTUAL_CACHED_RULE_TAIL_TWINS;
 "SOURCE_ACTUAL_CACHED_GEN_REC_TWINS",SOURCE_ACTUAL_CACHED_GEN_REC_TWINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED GENERATOR TWINS VERIFIED] %s\n%!" name)source_actual_cached_generator_twins_theorems;;
