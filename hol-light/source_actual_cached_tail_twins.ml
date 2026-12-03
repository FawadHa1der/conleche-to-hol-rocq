(* Literal constructor, recursor and projection-table additions at
   twin indices. PASS environment fields may differ; all checked metadata
   and every cached success/error effect agree. Erased and recursive
   single-constructor cases retain the actual table-installation branch. *)
open Con_leche;;
open Source_actual_cached_tail_entry;;
open Source_actual_cached_index_sorts;;
open Source_actual_cached_tables;;
open Source_actual_cached_rec_store;;
open Source_actual_cached_block_tail;;
open Source_actual_cached_generator_twins;;
open Source_actual_cached_prefix_congruence;;
open Source_actual_cached_pass_twins;;
open Source_cached_relational_push;;
open Source_cached_separable_twins;;
open Source_cached_core_congruence;;
open Source_cached_index_congruence;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_block_pass_records;;
open Source_inference;;
let SOURCE_CACHED_LIFT_BIND_FUNCTION = prove
 (`!first:source_error+A. !next:A->source_error+B.
   source_cachedLift(source_bind first next)=
    source_cachedBind(source_cachedLift first)(\a.source_cachedLift(next a))`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_CACHED_BIND;SOURCE_CACHED_LIFT_BIND]);;
let SOURCE_CACHED_LIFT_RETURN_FUNCTION = prove
 (`(!a:A.source_cachedLift(INR a)=source_cachedPure a) /\
   (!err:source_error.source_cachedLift(INL err)=source_cachedThrow err:
     source_cached_state->source_error+(A#source_cached_state))`,
  REWRITE_TAC[FUN_EQ_THM;SOURCE_CACHED_LIFT;SOURCE_BIND_INL;SOURCE_BIND_INR;
    SOURCE_CACHED_PURE;SOURCE_CACHED_THROW]);;
let SOURCE_INDEXED_PUSHED_PUSH_ALL = prove
 (`!cs left right.source_indexedPushedFrom left right
   (source_indexedPushAll cs left)(source_indexedPushAll cs right)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN
  MAP_EVERY EXISTS_TAC[`cs:constant_info list`;`[]:source_proj_table list`] THEN
  REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_TABLES]);;
let SOURCE_INDEXED_SUM_CTORS_PUSHED = prove
 (`!cs np left right.source_indexedPushedFrom left right
   (source_indexedConsSumCtors cs np left)(source_indexedConsSumCtors cs np right)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEXED_CONS_SUM_CTORS;SOURCE_INDEXED_PUSHED_REFL] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_PUSH;SOURCE_INDEXED_PUSHED_TRANS]);;
let SOURCE_INDEXED_BLOCK_CTORS_PUSHED = prove
 (`!css np left right.source_indexedPushedFrom left right
   (source_indexedConsBlockCtors css np left)(source_indexedConsBlockCtors css np right)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_CTORS;SOURCE_INDEXED_PUSHED_REFL] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_SUM_CTORS_PUSHED;SOURCE_INDEXED_PUSHED_TRANS]);;
let SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_CONGRUENCE = prove
 (`!members fuel mode left right p.source_cachedReadEq left right ==>
   source_actualCachedBlockIdxSorts members fuel mode left p=
    source_actualCachedBlockIdxSorts members fuel mode right p`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS;SOURCE_ACTUAL_CACHED_FIELD_SORTS_CONGRUENCE]);;
let SOURCE_ACTUAL_CACHED_TAIL_ENTRY_TWINS = prove
 (`!fuel mode left right qL qR.
   source_indexedTwin left right /\ source_passEraseEnv qL=source_passEraseEnv qR ==>
   source_cachedRelRun(source_indexedPushedPayload left right)
    (source_actualCachedTailEntry fuel mode left qL)(source_actualCachedTailEntry fuel mode right qR)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PASS_ERASE_ENV_FIELDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedReadEq left right` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE;SOURCE_CACHED_READ_EQ];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_TAIL_ENTRY;LET_DEF;LET_END_DEF;
    SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_CONGRUENCE] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_PURE THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD;FST;SND;SOURCE_INDEXED_BLOCK_CTORS_PUSHED]);;
let SOURCE_ACTUAL_CACHED_STRUCT_TABLE_TWINS = prove
 (`!exclusive key t c lps np nf sort guards cv left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedStructProjTable exclusive key t c lps np nf sort guards cv left)
    (source_actualCachedStructProjTable exclusive key t c lps np nf sort guards cv right)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!n.source_indexedFind left n=source_indexedFind right n) /\
    (!n.source_indexedFindTable left n=source_indexedFindTable right n)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_INDEXED_TWIN_TABLE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedConstsResolve exclusive key left=source_cachedConstsResolve exclusive key right`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_CACHED_RESOLUTION_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_STRUCT_PROJ_TABLE;SOURCE_CACHED_LIFT_BIND_FUNCTION] THEN
  REPEAT(MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN GEN_TAC) THEN
  REWRITE_TAC[SOURCE_CACHED_LIFT_RETURN_FUNCTION] THEN
  SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_TABLE]);;
let SOURCE_ACTUAL_CACHED_TABLE_STEP_TWINS = prove
 (`!ctors sortss exclusive key p ms left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedTableStep exclusive key p ms ctors sortss left)
    (source_actualCachedTableStep exclusive key p ms ctors sortss right)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_val#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(constant_val#num)list`(cases "list")) THENL
   [ALL_TAC;SIMP_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL]] THEN
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t':(klevel list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP] THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_STRUCT_TABLE_TWINS;
      SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL];
    SIMP_TAC[SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TABLES_TWINS = prove
 (`!entries exclusive key p left right.source_indexedTwin left right ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedBlockTables entries exclusive key p left)
    (source_actualCachedBlockTables entries exclusive key p right)`,
  LIST_INDUCT_TAC THENL
   [SIMP_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TABLES;SOURCE_CACHED_REL_PURE;SOURCE_INDEXED_PUSHED_REFL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TABLES] THEN
    MATCH_MP_TAC SOURCE_CACHED_REL_BIND_PUSH THEN
    ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP_TWINS]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TAIL_TWINS = prove
 (`!fuel mode exclusive key block left right qL qR.
   source_indexedTwin left right /\ source_passEraseEnv qL=source_passEraseEnv qR ==>
   source_cachedRelRun(source_indexedPushedFrom left right)
    (source_actualCachedBlockTail fuel mode exclusive key block left qL)
    (source_actualCachedBlockTail fuel mode exclusive key block right qR)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_passEraseEnv qL=source_passEraseEnv qR`) THEN
  REWRITE_TAC[SOURCE_PASS_ERASE_ENV_FIELDS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TAIL] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND THEN
  EXISTS_TAC `source_indexedPushedPayload left right:
    (source_indexed_env#(klevel list)list)->(source_indexed_env#(klevel list)list)->bool` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_TAIL_ENTRY_TWINS];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`a:source_indexed_env#(klevel list)list`;`b:source_indexed_env#(klevel list)list`] THEN
  REWRITE_TAC[SOURCE_INDEXED_PUSHED_PAYLOAD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedTwin(FST(a:source_indexed_env#(klevel list)list))(FST b) /\
    source_indexedFind(FST a)=source_indexedFind(FST b)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_TWINS;SOURCE_INDEXED_TWIN];ALL_TAC] THEN
  ASM_SIMP_TAC[LET_DEF;LET_END_DEF;SOURCE_ACTUAL_CACHED_GEN_REC_TWINS] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_BIND_SAME THEN X_GEN_TAC `out:(constant_val#source_target_major#kexpr list)list` THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CACHED_REL_MONO THEN
  EXISTS_TAC `source_indexedPushedFrom
   (source_indexedPushAll(source_blockRecInfosTF out(source_indexedFind(FST(a:source_indexed_env#(klevel list)list)))(source_passShape qR)0)(FST a))
   (source_indexedPushAll(source_blockRecInfosTF out(source_indexedFind(FST(a:source_indexed_env#(klevel list)list)))(source_passShape qR)0)(FST(b:source_indexed_env#(klevel list)list)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_BLOCK_TABLES_TWINS THEN
    ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_PUSH_ALL;SOURCE_INDEXED_PUSHED_TWINS];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[SOURCE_INDEXED_PUSHED_PUSH_ALL;SOURCE_INDEXED_PUSHED_TRANS]]);;
let source_actual_cached_tail_twins_theorems=[
 "SOURCE_CACHED_LIFT_BIND_FUNCTION",SOURCE_CACHED_LIFT_BIND_FUNCTION;
 "SOURCE_CACHED_LIFT_RETURN_FUNCTION",SOURCE_CACHED_LIFT_RETURN_FUNCTION;
 "SOURCE_INDEXED_PUSHED_PUSH_ALL",SOURCE_INDEXED_PUSHED_PUSH_ALL;
 "SOURCE_INDEXED_SUM_CTORS_PUSHED",SOURCE_INDEXED_SUM_CTORS_PUSHED;
 "SOURCE_INDEXED_BLOCK_CTORS_PUSHED",SOURCE_INDEXED_BLOCK_CTORS_PUSHED;
 "SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_CONGRUENCE",SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_CONGRUENCE;
 "SOURCE_ACTUAL_CACHED_TAIL_ENTRY_TWINS",SOURCE_ACTUAL_CACHED_TAIL_ENTRY_TWINS;
 "SOURCE_ACTUAL_CACHED_STRUCT_TABLE_TWINS",SOURCE_ACTUAL_CACHED_STRUCT_TABLE_TWINS;
 "SOURCE_ACTUAL_CACHED_TABLE_STEP_TWINS",SOURCE_ACTUAL_CACHED_TABLE_STEP_TWINS;
 "SOURCE_ACTUAL_CACHED_BLOCK_TABLES_TWINS",SOURCE_ACTUAL_CACHED_BLOCK_TABLES_TWINS;
 "SOURCE_ACTUAL_CACHED_BLOCK_TAIL_TWINS",SOURCE_ACTUAL_CACHED_BLOCK_TAIL_TWINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED TAIL TWINS VERIFIED] %s\n%!" name)source_actual_cached_tail_twins_theorems;;
