(* The executed former/flush/constructor prefix of checkBlockPassS.
   The temporary indexed environment and its projection reads are derived
   from the actual push sequence, not supplied as an extra invariant. *)
open Con_leche;;
open Source_actual_cached_former_install;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_constructor;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_block_shape;;
open Source_block_formers;;
open Source_block_constructors;;
open Source_block_retention;;
open Source_block_level_lists;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_lambda;;
let SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE = prove
 (`!mode env p isRec.source_fuelMonotone
   (\f.source_checkBlockInds(source_pureKnot mode f)env p isRec)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_INDS] THEN
  STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_CONSTANT] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE;LET_DEF;LET_END_DEF;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_FORMER_READS = prove
 (`!fuel mode exclusive key before p isRec st fe1 cvs p1 next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockInds fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((fe1,cvs,p1),next) ==>
   source_fullTablesWF(source_indexedEnv fe1) /\
   (!name.source_indexedFind fe1 name=Env_find(source_flattenEnv(source_indexedEnv fe1))name) /\
   (!name field.source_indexedFindProj fe1 name field=
    Env_findProj(source_flattenEnv(source_indexedEnv fe1))name field) /\
   source_indexedEnv fe1=source_fullSetConsts(env_consts(source_flattenEnv(source_indexedEnv fe1)))before`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `before:source_full_env`;`p:source_block_shape`;`isRec:bool`;`st:source_cached_state`;
    `fe1:source_indexed_env`;`cvs:constant_val list`;`p1:source_block_shape`;`next:source_cached_state`]
    SOURCE_ACTUAL_CACHED_BLOCK_INDS_SIMULATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesWF(source_indexedEnv fe1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_SAME_TABLES_WF THEN EXISTS_TAC `before:source_full_env` THEN
    ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SHAPE;SOURCE_CHECK_INDS_PRESENT];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[ASSUME `fe1=source_indexedMake(source_indexedEnv fe1)`] THEN
    REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_INDEXED_MAKE_ENV;GSYM SOURCE_FLATTEN_FIND];
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ASSUME `fe1=source_indexedMake(source_indexedEnv fe1)`] THEN
    REWRITE_TAC[SOURCE_INDEXED_FIND_PROJ;SOURCE_INDEXED_MAKE_TABLE;SOURCE_INDEXED_MAKE_ENV;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_SIMP_TAC[SOURCE_FULL_PROJECTION_REFINEMENT];
    REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FLATTEN_ENV;env_consts] THEN
    ASM_MESON_TAC[SOURCE_FULL_ENV_REBUILD]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX = new_definition
 `source_actualCachedBlockCtorPrefix fuel mode exclusive key fe p isRec=
  source_cachedBind(source_actualCachedBlockInds fuel mode exclusive key fe p isRec)(\ind.
  let fe1=FST ind in let cvs=FST(SND ind) in let p1=SND(SND ind) in
  source_cachedBind source_cachedFlush(\unused.
  source_cachedBind(source_actualCachedBlockCtors(source_zip(source_bs_members p1)cvs)
    fuel mode exclusive key fe1 fe1 p1)(\cs.
   source_cachedPure(fe1,cvs,p1,FST cs,SND cs))))`;;
let SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec st fe1 cvs p1 ctors sorts next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockCtorPrefix fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((fe1,cvs,p1,ctors,sorts),next) ==>
   fe1=source_indexedMake(source_indexedEnv fe1) /\
   source_fullTablesWF(source_indexedEnv fe1) /\
   source_fullTables(source_indexedEnv fe1)=source_fullTables before /\
   source_indexedEnv fe1=source_fullSetConsts(env_consts(source_flattenEnv(source_indexedEnv fe1)))before /\
   source_envScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   ALL(\cv.source_frame 0(cv_type cv))cvs /\
   ALL(ALL(\c.source_frame 0(cv_type(FST c))))ctors /\
   ?f.source_checkBlockInds(source_pureKnot mode f)(source_flattenEnv before)p isRec=
      INR(source_flattenEnv(source_indexedEnv fe1),cvs,p1) /\
    source_checkBlockCtors(source_pureKnot mode f)(source_flattenEnv(source_indexedEnv fe1))
     (source_flattenEnv(source_indexedEnv fe1))p1(source_zip(source_bs_members p1)cvs)=INR(ctors,sorts)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?middle.
   source_actualCachedBlockInds fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((fe1,cvs,p1),middle) /\
   source_actualCachedBlockCtors(source_zip(source_bs_members p1)cvs)fuel mode exclusive key fe1 fe1 p1
    (source_cachedFlushed middle)=INR((ctors,sorts),next)`
   (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `source_actualCachedBlockCtorPrefix fuel mode exclusive key(source_indexedMake before)p isRec st=
     INR((fe1,cvs,p1,ctors,sorts),next)` THEN
    REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_FLUSH_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR_EQ] THEN
    MESON_TAC[PAIR];ALL_TAC] THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
    `before:source_full_env`;`p:source_block_shape`;`isRec:bool`;`st:source_cached_state`;
    `fe1:source_indexed_env`;`cvs:constant_val list`;`p1:source_block_shape`;`middle:source_cached_state`]
    SOURCE_ACTUAL_CACHED_BLOCK_INDS_SIMULATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesWF(source_indexedEnv fe1) /\
   (!name.source_indexedFind fe1 name=Env_find(source_flattenEnv(source_indexedEnv fe1))name) /\
   (!name field.source_indexedFindProj fe1 name field=
    Env_findProj(source_flattenEnv(source_indexedEnv fe1))name field) /\
   source_indexedEnv fe1=source_fullSetConsts(env_consts(source_flattenEnv(source_indexedEnv fe1)))before`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_FORMER_READS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.source_frame 0(cv_type(SND m)))(source_zip(source_bs_members p1)cvs)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_bs_members p1`;`cvs:constant_val list`;`\m:source_member_shape.T`;
     `\cv.source_frame 0(cv_type cv)`]SOURCE_ZIP_ALL) THEN ASM_REWRITE_TAC[ALL_T];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   ALL(ALL(\c.source_frame 0(cv_type(FST c))))ctors /\
   source_fuelRuns(\f.source_checkBlockCtors(source_pureKnot mode f)
     (source_flattenEnv(source_indexedEnv fe1))(source_flattenEnv(source_indexedEnv fe1))p1
     (source_zip(source_bs_members p1)cvs))(ctors,sorts)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CTORS_SIMULATION;FST];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE;SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE;
    SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[]);;
let source_actual_cached_block_prefix_theorems=[
 "SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE",SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_FORMER_READS",SOURCE_ACTUAL_CACHED_FORMER_READS;
 "SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK PREFIX VERIFIED] %s\n%!" name)source_actual_cached_block_prefix_theorems;;
