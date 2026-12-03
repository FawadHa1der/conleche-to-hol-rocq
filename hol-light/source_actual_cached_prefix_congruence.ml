(* Actual former/constructor prefix congruence. Telescope normalization,
   descending domain/field checks and the accepted Prop elimination guards
   keep their source order and complete stateful results. *)
open Con_leche;;
open Source_actual_cached_decl_congruence;;
open Source_actual_cached_knot_congruence;;
open Source_cached_core_congruence;;
open Source_cached_index_congruence;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_cached_relational_push;;
open Source_cached_calls;;
open Source_actual_cached_former_install;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_block_telescope;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_block_former;;
open Source_actual_cached_field_sorts;;
open Source_actual_cached_constructor;;
let SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_CONGRUENCE = prove
 (`!n fuel mode left right d e.source_cachedReadEq left right ==>
   source_actualCachedWhnfTelescope n fuel mode left d e=
    source_actualCachedWhnfTelescope n fuel mode right d e`,
  INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_DOMS_AT_CONGRUENCE = prove
 (`!n fuel mode left right kind off fvs doms.source_cachedReadEq left right ==>
   source_actualCachedDomsAt n fuel mode left kind off fvs doms=
    source_actualCachedDomsAt n fuel mode right kind off fvs doms`,
  INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_DOMS_AT;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_CONGRUENCE = prove
 (`!fuel mode exclusive key left right cv n cv0.source_cachedReadEq left right ==>
   source_actualCachedSumTeleNormalize fuel mode exclusive key left cv n cv0=
    source_actualCachedSumTeleNormalize fuel mode exclusive key right cv n cv0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SUM_TELE_CONGRUENCE = prove
 (`!fuel mode exclusive key left right cv n cv0.source_cachedReadEq left right ==>
   source_actualCachedSumTele fuel mode exclusive key left cv n cv0=
    source_actualCachedSumTele fuel mode exclusive key right cv n cv0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SUM_TELE;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELE_CONGRUENCE = prove
 (`!fuel mode exclusive key left right np ms.source_cachedReadEq left right ==>
   source_actualCachedBlockTele fuel mode exclusive key left np ms=
    source_actualCachedBlockTele fuel mode exclusive key right np ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_SUM_TELE_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TELES_CONGRUENCE = prove
 (`!members fuel mode exclusive key left right np.source_cachedReadEq left right ==>
   source_actualCachedBlockTeles members fuel mode exclusive key left np=
    source_actualCachedBlockTeles members fuel mode exclusive key right np`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_BLOCK_TELE_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_AGREE_CONGRUENCE = prove
 (`!qs fuel mode left right np cv0 s0.source_cachedReadEq left right ==>
   source_actualCachedBlockAgree qs fuel mode left np cv0 s0=
    source_actualCachedBlockAgree qs fuel mode right np cv0 s0`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_DOMS_AT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE = prove
 (`!n fuel mode left right prop large s np fvs idxArgs.source_cachedReadEq left right ==>
   source_actualCachedFieldSorts n fuel mode left prop large s np fvs idxArgs=
    source_actualCachedFieldSorts n fuel mode right prop large s np fvs idxArgs`,
  INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SUM_CTOR_CONGRUENCE = prove
 (`!fuel mode exclusive key left0 right0 left right t lps np ni s prop large cv nf cvTa.source_cachedReadEq left right /\
   (!name.source_indexedFind left0 name=source_indexedFind right0 name) ==>
   source_actualCachedSumCtor fuel mode exclusive key left0 left t lps np ni s prop large cv nf cvTa=
    source_actualCachedSumCtor fuel mode exclusive key right0 right t lps np ni s prop large cv nf cvTa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedConstsResolve left0=source_indexedConstsResolve right0`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_INDEXED_RESOLUTION_CONGRUENCE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SUM_CTOR;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_DOMS_AT_CONGRUENCE;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_SUM_CTORS_CONGRUENCE = prove
 (`!cs fuel mode exclusive key left0 right0 left right rootName lps np ni s prop large cvTa.source_cachedReadEq left right /\
   (!name.source_indexedFind left0 name=source_indexedFind right0 name) ==>
   source_actualCachedSumCtors cs fuel mode exclusive key left0 left rootName lps np ni s prop large cvTa=
    source_actualCachedSumCtors cs fuel mode exclusive key right0 right rootName lps np ni s prop large cvTa`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedConstsResolve left0=source_indexedConstsResolve right0`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_INDEXED_RESOLUTION_CONGRUENCE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_SUM_CTORS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_SUM_CTOR_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTORS_CONGRUENCE = prove
 (`!members fuel mode exclusive key left0 right0 left right p.source_cachedReadEq left right /\
   (!name.source_indexedFind left0 name=source_indexedFind right0 name) ==>
   source_actualCachedBlockCtors members fuel mode exclusive key left0 left p=
    source_actualCachedBlockCtors members fuel mode exclusive key right0 right p`,
  LIST_INDUCT_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedConstsResolve left0=source_indexedConstsResolve right0`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_INDEXED_RESOLUTION_CONGRUENCE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS;SOURCE_ACTUAL_CACHED_KNOT_CONGRUENCE;SOURCE_ACTUAL_CACHED_CONSTANT_CONGRUENCE;SOURCE_ACTUAL_CACHED_SUM_CTORS_CONGRUENCE]);;
let SOURCE_INDEXED_PUSHED_PAYLOAD = new_definition
 `source_indexedPushedPayload left right(a:source_indexed_env#A)(b:source_indexed_env#A) <=>
   source_indexedPushedFrom left right(FST a)(FST b) /\ SND a=SND b`;;
let SOURCE_INDEXED_FORMERS_PUSHED = prove
 (`!cvs p isRec i left right.source_indexedPushedFrom left right
   (source_indexedConsBlockInds cvs p isRec i left)(source_indexedConsBlockInds cvs p isRec i right)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS;SOURCE_INDEXED_PUSHED_REFL] THEN
  REPEAT GEN_TAC THEN ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TRANS;SOURCE_INDEXED_PUSHED_PUSH]);;
let SOURCE_ACTUAL_CACHED_BLOCK_INDS_TWINS = prove
 (`!fuel mode exclusive key left right p isRec.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedPayload left right)
    (source_actualCachedBlockInds fuel mode exclusive key left p isRec)
    (source_actualCachedBlockInds fuel mode exclusive key right p isRec)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_READ_EQ;SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS] THEN
  STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_CACHED_REL_THROW;SOURCE_ACTUAL_CACHED_BLOCK_TELE_CONGRUENCE;
    SOURCE_ACTUAL_CACHED_BLOCK_TELES_CONGRUENCE;SOURCE_ACTUAL_CACHED_BLOCK_AGREE_CONGRUENCE;
    LET_DEF;LET_END_DEF] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_PAYLOAD;FST;SND;SOURCE_INDEXED_FORMERS_PUSHED]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_TWINS = prove
 (`!fuel mode exclusive key left right p isRec.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedPayload left right)
    (source_actualCachedBlockCtorPrefix fuel mode exclusive key left p isRec)
    (source_actualCachedBlockCtorPrefix fuel mode exclusive key right p isRec)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN
  EXISTS_TAC `source_indexedPushedPayload left right:
    (source_indexed_env#constant_val list#source_block_shape)->
    (source_indexed_env#constant_val list#source_block_shape)->bool` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS_TWINS];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`a:source_indexed_env#constant_val list#source_block_shape`;
    `b:source_indexed_env#constant_val list#source_block_shape`] THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `source_cachedReadEq(FST(a:source_indexed_env#constant_val list#source_block_shape))(FST b) /\
    (!name.source_indexedFind(FST a)name=source_indexedFind(FST b)name)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS;SOURCE_CACHED_READ_EQ;
      SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;SOURCE_ACTUAL_CACHED_BLOCK_CTORS_CONGRUENCE] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_PURE THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD;FST;SND]);;
let source_actual_cached_prefix_congruence_theorems=[
 "SOURCE_INDEXED_FORMERS_PUSHED",SOURCE_INDEXED_FORMERS_PUSHED;
 "SOURCE_ACTUAL_CACHED_BLOCK_INDS_TWINS",SOURCE_ACTUAL_CACHED_BLOCK_INDS_TWINS;
 "SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_TWINS",SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_TWINS;
 "SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_CONGRUENCE",SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_DOMS_AT_CONGRUENCE",SOURCE_ACTUAL_CACHED_DOMS_AT_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_CONGRUENCE",SOURCE_ACTUAL_CACHED_SUM_TELE_NORMALIZE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SUM_TELE_CONGRUENCE",SOURCE_ACTUAL_CACHED_SUM_TELE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELE_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_TELE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_BLOCK_TELES_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_TELES_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_BLOCK_AGREE_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_AGREE_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE",SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SUM_CTOR_CONGRUENCE",SOURCE_ACTUAL_CACHED_SUM_CTOR_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_SUM_CTORS_CONGRUENCE",SOURCE_ACTUAL_CACHED_SUM_CTORS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_BLOCK_CTORS_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_CTORS_CONGRUENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PREFIX CONGRUENCE VERIFIED] %s\n%!" name)source_actual_cached_prefix_congruence_theorems;;
