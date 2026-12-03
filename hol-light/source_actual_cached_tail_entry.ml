(* The actual tail entry reads index universes, pushes every constructor
   into the retained index, then flushes before using the new environment. *)
open Con_leche;;
open Source_actual_cached_block_pass;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_constructor;;
open Source_actual_cached_classes;;
open Source_actual_cached_block_positivity;;
open Source_actual_cached_nest_roots;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_index_sorts;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_metadata;;
open Source_block_level_lists;;
open Source_block_decl_scope;;
open Source_block_iota_scopes;;
open Source_block_retention;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_projection_frames;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_CONS_SUM_CTORS = new_recursive_definition list_RECURSION
 `(!np fe.source_indexedConsSumCtors [] np fe=fe) /\
  (!c cs np fe.source_indexedConsSumCtors(CONS c cs)np fe=
   source_indexedConsSumCtors cs np(source_indexedPush fe(CICtor(FST c)np(SND c))))`;;
let SOURCE_INDEXED_CONS_BLOCK_CTORS = new_recursive_definition list_RECURSION
 `(!np fe.source_indexedConsBlockCtors [] np fe=fe) /\
  (!cs css np fe.source_indexedConsBlockCtors(CONS cs css)np fe=
   source_indexedConsBlockCtors css np(source_indexedConsSumCtors cs np fe))`;;
let SOURCE_INDEXED_CONS_SUM_CTORS_CANONICAL = prove
 (`!cs np before.source_indexedConsSumCtors cs np(source_indexedMake before)=
   source_indexedMake(source_fullSetConsts(env_consts(source_consSumCtors np cs(source_flattenEnv before)))before)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_CONS_SUM_CTORS;SOURCE_CONS_SUM_CTORS;SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_SET_CONSTS] THEN
    STRUCT_CASES_TAC(ISPEC `before:source_full_env`(cases "source_full_env")) THEN
    REWRITE_TAC[SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_SUM_CTORS;SOURCE_INDEXED_PUSH_MAKE;SOURCE_CONS_SUM_CTORS;
   SOURCE_FLATTEN_ADD_CONST] THEN REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES]);;
let SOURCE_INDEXED_CONS_BLOCK_CTORS_CANONICAL = prove
 (`!css np before.source_indexedConsBlockCtors css np(source_indexedMake before)=
   source_indexedMake(source_fullSetConsts(env_consts(source_consBlockCtors np css(source_flattenEnv before)))before)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_CTORS;SOURCE_CONS_BLOCK_CTORS;SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_SET_CONSTS] THEN
    STRUCT_CASES_TAC(ISPEC `before:source_full_env`(cases "source_full_env")) THEN
    REWRITE_TAC[SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_CTORS;SOURCE_INDEXED_CONS_SUM_CTORS_CANONICAL] THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN
  ASM_SIMP_TAC[SOURCE_FULL_LIFT_REFINEMENT;SOURCE_CONS_SUM_CTORS_TABLES] THEN
  REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_ORIGINAL_PASS_CTOR_DECLARATIONS = prove
 (`!r before p isRec q.source_checkBlockPass r before p isRec=INR q ==>
   ALL(ALL(\c.source_closedWithParams(cv_lparams(FST c))(cv_type(FST c))))(source_passCtors q)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_CTORS] THEN ASM_MESON_TAC[SOURCE_BLOCK_CTORS_DECL_SCOPE;PAIR]);;
let SOURCE_ACTUAL_CACHED_TAIL_ENTRY = new_definition
 `source_actualCachedTailEntry fuel mode fe q=
   source_cachedBind(source_actualCachedBlockIdxSorts
    (source_zip(source_bs_members(source_passShape q))(source_passFormers q))fuel mode fe(source_passShape q))(\isorts.
   let fe2=source_indexedConsBlockCtors(source_passCtors q)(source_bs_nP(source_passShape q))fe in
   source_cachedBind source_cachedFlush(\unused.source_cachedPure(fe2,isorts)))`;;
let SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE = prove
 (`!mode before p isRec.source_fuelMonotone
   (\f.source_checkBlockPass(source_pureKnot mode f)before p isRec)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE] THEN
  GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_POSITIVITY_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_TAIL_ENTRY_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec initial fe1 q st fe2 isorts next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)initial /\
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec initial=INR((fe1,q),st) /\
   source_actualCachedTailEntry fuel mode fe1 q st=INR((fe2,isorts),next) ==>
   source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q) /\
   fe2=source_indexedMake(source_indexedEnv fe2) /\
   source_fullTablesWF(source_indexedEnv fe2) /\
   source_fullTables(source_indexedEnv fe2)=source_fullTables before /\
   source_envScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_cachedOK mode(source_flattenEnv(source_indexedEnv fe2))next /\
   ?f.source_checkBlockPass(source_pureKnot mode f)before p isRec=INR q /\
    source_checkBlockIdxSorts(source_pureKnot mode f)(source_flattenEnv(source_passEnv q))
     (source_passShape q)(source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR isorts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
   `before:source_full_env`;`p:source_block_shape`;`isRec:bool`;`initial:source_cached_state`;
   `fe1:source_indexed_env`;`q:source_block_pass`;`st:source_cached_state`]SOURCE_ACTUAL_CACHED_BLOCK_PASS_SIMULATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?middle.
   source_actualCachedBlockIdxSorts(source_zip(source_bs_members(source_passShape q))(source_passFormers q))
    fuel mode fe1(source_passShape q)st=INR(isorts,middle) /\
   fe2=source_indexedConsBlockCtors(source_passCtors q)(source_bs_nP(source_passShape q))fe1 /\
   next=source_cachedFlushed middle`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TAIL_ENTRY;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_FLUSH_RUN;
     SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `(!name.source_indexedFind fe1 name=Env_find(source_flattenEnv(source_passEnv q))name) /\
   (!name field.source_indexedFindProj fe1 name field=Env_findProj(source_flattenEnv(source_passEnv q))name field)`
   STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `fe1=source_indexedMake(source_indexedEnv fe1)`] THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;GSYM SOURCE_FLATTEN_FIND;SOURCE_INDEXED_FIND_PROJ;
     SOURCE_INDEXED_MAKE_TABLE;SOURCE_INDEXED_MAKE_ENV;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_SIMP_TAC[SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m.source_frame 0(cv_type(SND m)))
   (source_zip(source_bs_members(source_passShape q))(source_passFormers q))` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`source_bs_members(source_passShape q)`;`source_passFormers q`;
     `\m:source_member_shape.T`;`\cv.source_frame 0(cv_type cv)`]SOURCE_ZIP_ALL) THEN
    ASM_REWRITE_TAC[ALL_T];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_passEnv q))middle /\
   source_fuelRuns(\f.source_checkBlockIdxSorts(source_pureKnot mode f)(source_flattenEnv(source_passEnv q))
    (source_passShape q)(source_zip(source_bs_members(source_passShape q))(source_passFormers q)))isorts`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q) /\
   fe2=source_indexedMake(source_indexedEnv fe2) /\
   source_flattenEnv(source_indexedEnv fe2)=source_consBlockCtors(source_bs_nP(source_passShape q))
    (source_passCtors q)(source_flattenEnv(source_passEnv q))`
   STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_CTORS_CANONICAL;SOURCE_INDEXED_MAKE_ENV] THEN
    MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS_TABLES];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv(source_indexedEnv fe2))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE THEN
    ASM_MESON_TAC[SOURCE_ORIGINAL_PASS_CTOR_DECLARATIONS;SOURCE_FUEL_RUNS];ALL_TAC] THEN
  SUBGOAL_THEN `source_rulesScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv fe2))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_CTORS_IOTA_SCOPE;SOURCE_IOTA_SCOPED];ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_CTORS_IOTA_SCOPE;SOURCE_IOTA_SCOPED];
      ASM_MESON_TAC[REWRITE_RULE[ENV_FINDPROJ]SOURCE_PROJECTION_SCOPED;SOURCE_CONS_BLOCK_CTORS_TABLES]];ALL_TAC] THEN
  SUBGOAL_THEN `source_fullTablesWF(source_indexedEnv fe2) /\
   source_fullTables(source_indexedEnv fe2)=source_fullTables before` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FULL_SET_RESULT_WF;SOURCE_BLOCK_CTORS_PRESENT];
      ASM_REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE;SOURCE_CACHED_FLUSH_OK];
    MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE;SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE]]);;
let source_actual_cached_tail_entry_theorems=[
 "SOURCE_INDEXED_CONS_SUM_CTORS_CANONICAL",SOURCE_INDEXED_CONS_SUM_CTORS_CANONICAL;
 "SOURCE_INDEXED_CONS_BLOCK_CTORS_CANONICAL",SOURCE_INDEXED_CONS_BLOCK_CTORS_CANONICAL;
 "SOURCE_ORIGINAL_PASS_CTOR_DECLARATIONS",SOURCE_ORIGINAL_PASS_CTOR_DECLARATIONS;
 "SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE",SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TAIL_ENTRY_SIMULATION",SOURCE_ACTUAL_CACHED_TAIL_ENTRY_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED TAIL ENTRY VERIFIED] %s\n%!" name)source_actual_cached_tail_entry_theorems;;
