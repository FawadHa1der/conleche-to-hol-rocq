(* Actual structWalkersC table installation. The local DAG walkers
   affect neither CState nor the index until the final table push. *)
open Con_leche;;
open Source_cached_projection_walk;;
open Source_cached_resolution_walk;;
open Source_cached_install_guards;;
open Source_cached_calls;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_projection_install;;
open Source_projection_syntax;;
open Source_block_table_invariant;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_STRUCT_PROJ_TABLE = new_definition
 `source_actualCachedStructProjTable exclusive key t c lps np nf sort guards cv fe=
   source_cachedLift(
   source_bind(source_unwrap SourceInternal SourceCtorTelescope
    (source_cachedProjBodies exclusive key t np nf(cv_type cv)))(\bodies.
   source_bind(source_guard(LENGTH bodies=nf /\ ALL(\body.~source_hasFvar body /\
    source_exprParams lps body /\ source_cachedConstsResolve exclusive key fe body /\
    looseBVarsBounded(np+1)body)bodies)SourceInternal SourceLooseVariable)(\unused.
   source_bind(source_guard(~(source_indexedFind fe t=NONE))SourceInternal SourceMissingContainer)(\unused.
   source_bind(source_guard(source_indexedFindTable fe t=NONE)SourceInvalid SourceDuplicateName)(\unused.
    INR(source_indexedPushTable fe(SourceProjTable t lps np c nf sort bodies guards)))))))`;;
let SOURCE_ACTUAL_CACHED_STRUCT_TABLE_CANONICAL = prove
 (`!exclusive key t c lps np nf sort guards cv before st out next.
   source_actualCachedStructProjTable exclusive key t c lps np nf sort guards cv(source_indexedMake before)st=
    INR(out,next) <=>
   next=st /\ ?after.source_checkStructProjTable t c lps np nf sort guards cv before=INR after /\
    out=source_indexedMake after`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!e.source_cachedConstsResolve exclusive key(source_indexedMake before)e=
   source_constsResolve(source_flattenEnv before)e` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT THEN
    REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_STRUCT_PROJ_TABLE;SOURCE_CACHED_LIFT_RUN;
   SOURCE_CACHED_PROJ_BODIES_SPEC;SOURCE_CHECK_STRUCT_PROJ_TABLE;
   SOURCE_INDEXED_MAKE_FIND;SOURCE_INDEXED_MAKE_TABLE;SOURCE_INDEXED_PUSH_TABLE_MAKE;
   SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_TABLE_STEP = new_definition
 `source_actualCachedTableStep exclusive key p ms ctors sortss fe=
   match ctors,sortss with [(cv,nf)],[sorts] ->
    if source_ms_nIdx ms=0 then
     source_actualCachedStructProjTable exclusive key(cv_name(source_ms_cvT ms))(cv_name cv)
      (source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
      (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe
    else source_cachedPure fe | _ -> source_cachedPure fe`;;
let SOURCE_ACTUAL_CACHED_TABLE_STEP_CANONICAL = prove
 (`!ctors sortss exclusive key p ms before st out next.
   source_actualCachedTableStep exclusive key p ms ctors sortss(source_indexedMake before)st=INR(out,next) <=>
   next=st /\ ?after.source_tableStep p ms ctors sortss before=INR after /\ out=source_indexedMake after`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_TABLE_STEP;SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_val#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(constant_val#num)list`(cases "list")) THENL
   [ALL_TAC;
    REWRITE_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_TABLE_STEP;SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN MESON_TAC[]] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_TABLE_STEP;SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t':(klevel list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP;SOURCE_TABLE_STEP] THEN REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_STRUCT_TABLE_CANONICAL;
     SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TABLES = new_recursive_definition list_RECURSION
 `(!exclusive key p fe.source_actualCachedBlockTables [] exclusive key p fe=source_cachedPure fe) /\
  (!entry rest exclusive key p fe.source_actualCachedBlockTables(CONS entry rest)exclusive key p fe=
   source_cachedBind(source_actualCachedTableStep exclusive key p(FST entry)(FST(SND entry))(SND(SND entry))fe)
    (source_actualCachedBlockTables rest exclusive key p))`;;
let SOURCE_ACTUAL_CACHED_BLOCK_TABLES_CANONICAL = prove
 (`!entries exclusive key p before st out next.
   source_actualCachedBlockTables entries exclusive key p(source_indexedMake before)st=INR(out,next) <=>
   next=st /\ ?after.source_checkBlockTables p entries before=INR after /\ out=source_indexedMake after`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TABLES;SOURCE_CHECK_BLOCK_TABLES;SOURCE_CACHED_PURE_RUN;injectivity "sum"] THEN
    MESON_TAC[];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
   `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TABLES;FST;SND;SOURCE_BLOCK_TABLES_STEP;
   SOURCE_CACHED_BIND_RUN;SOURCE_BIND_SUCCESS] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TABLE_STEP_CANONICAL]);;
let source_actual_cached_tables_theorems=[
 "SOURCE_ACTUAL_CACHED_STRUCT_TABLE_CANONICAL",SOURCE_ACTUAL_CACHED_STRUCT_TABLE_CANONICAL;
 "SOURCE_ACTUAL_CACHED_TABLE_STEP_CANONICAL",SOURCE_ACTUAL_CACHED_TABLE_STEP_CANONICAL;
 "SOURCE_ACTUAL_CACHED_BLOCK_TABLES_CANONICAL",SOURCE_ACTUAL_CACHED_BLOCK_TABLES_CANONICAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED TABLES VERIFIED] %s\n%!" name)source_actual_cached_tables_theorems;;
