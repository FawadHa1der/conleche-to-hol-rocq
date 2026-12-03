(* The literal indexed former installer. All types are checked against
   the original environment before any former is pushed. The returned
   state's old-environment memo validity is kept distinct from the next
   environment's validity after the driver's actual flush. *)
open Con_leche;;
open Source_actual_cached_block_former;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_accepted_structural;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_formers;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_inference;;
let SOURCE_INDEXED_CONS_BLOCK_INDS = new_recursive_definition list_RECURSION
 `(!p isRec i fe.source_indexedConsBlockInds [] p isRec i fe=fe) /\
  (!cv rest p isRec i fe.source_indexedConsBlockInds(CONS cv rest)p isRec i fe=
   source_indexedConsBlockInds rest p isRec(SUC i)
    (source_indexedPush fe(CIIndAll cv(source_blockCapsAt p i isRec))))`;;
let SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL = prove
 (`!cvs p isRec i before.
   source_indexedConsBlockInds cvs p isRec i(source_indexedMake before)=
   source_indexedMake(source_fullSetConsts
    (env_consts(source_consBlockInds p isRec cvs i(source_flattenEnv before)))before)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS;SOURCE_CONS_BLOCK_INDS;
     SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_SET_CONSTS] THEN
    STRUCT_CASES_TAC(ISPEC `before:source_full_env`(cases "source_full_env")) THEN
    REWRITE_TAC[SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS;SOURCE_INDEXED_PUSH_MAKE;
    SOURCE_CONS_BLOCK_INDS;SOURCE_FLATTEN_ADD_CONST] THEN
  REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES]);;
let SOURCE_ACTUAL_CACHED_BLOCK_INDS = new_definition
 `source_actualCachedBlockInds fuel mode exclusive key fe p isRec=
   match source_bs_members p with [] -> source_cachedThrow(MK_source_error SourceInternal SourceNoFormer)
   | CONS ms rest ->
    source_cachedBind(source_actualCachedBlockTele fuel mode exclusive key fe(source_bs_nP p)ms)(\q.
    source_cachedBind(source_actualCachedBlockTeles rest fuel mode exclusive key fe(source_bs_nP p))(\qs.
    source_cachedBind(source_actualCachedBlockAgree qs fuel mode fe(source_bs_nP p)(FST q)(SND q))(\unused.
     let p1=source_blockWithSort p(SND q) in let cvs=CONS(FST q)(MAP FST qs) in
     source_cachedPure(source_indexedConsBlockInds cvs p1 isRec 0 fe,cvs,p1))))`;;
let SOURCE_ACTUAL_CACHED_BLOCK_INDS_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec st out cvs p1 next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockInds fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((out,cvs,p1),next) ==>
   out=source_indexedMake(source_indexedEnv out) /\
   ALL(\cv.source_frame 0(cv_type cv))cvs /\
   source_fullTables(source_indexedEnv out)=source_fullTables before /\
   source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
   source_envScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_cachedOK mode(source_flattenEnv(source_indexedEnv out))(source_cachedFlushed next) /\
   ?f.source_checkBlockInds(source_pureKnot mode f)(source_flattenEnv before)p isRec=
     INR(source_flattenEnv(source_indexedEnv out),cvs,p1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ms rest q qs s1 s2 unit.
   source_bs_members p=CONS ms rest /\
   source_actualCachedBlockTele fuel mode exclusive key(source_indexedMake before)(source_bs_nP p)ms st=
    INR(q,s1) /\
   source_actualCachedBlockTeles rest fuel mode exclusive key(source_indexedMake before)(source_bs_nP p)s1=
    INR(qs,s2) /\
   source_actualCachedBlockAgree qs fuel mode(source_indexedMake before)(source_bs_nP p)(FST q)(SND q)s2=
    INR(unit,next) /\
   p1=source_blockWithSort p(SND q) /\ cvs=CONS(FST q)(MAP FST qs) /\
   out=source_indexedConsBlockInds cvs p1 isRec 0(source_indexedMake before)`
   (X_CHOOSE_THEN `ms:source_member_shape`(X_CHOOSE_THEN `rest:source_member_shape list`
    (X_CHOOSE_THEN `q:constant_val#klevel`(X_CHOOSE_THEN `qs:(constant_val#klevel)list`
     (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state`
      (X_CHOOSE_THEN `unit:bool` STRIP_ASSUME_TAC))))))) THENL
   [UNDISCH_TAC `source_actualCachedBlockInds fuel mode exclusive key(source_indexedMake before)p isRec st=
     INR((out,cvs,p1),next)` THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_INDS] THEN
    STRUCT_CASES_TAC(ISPEC `source_bs_members p`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv before) /\ source_rulesScoped(source_flattenEnv before) /\
   source_ruleRhsScoped(source_flattenEnv before) /\ source_projectionScoped(source_flattenEnv before) /\
   (!name.source_indexedFind(source_indexedMake before)name=Env_find(source_flattenEnv before)name) /\
   (!name field.source_indexedFindProj(source_indexedMake before)name field=
    Env_findProj(source_flattenEnv before)name field)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND;SOURCE_INDEXED_FIND_PROJ;
     SOURCE_INDEXED_MAKE_TABLE;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_FUELED_PREFIX_SHAPE;
      SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s1 /\ source_frame 0(cv_type(FST q)) /\
   source_fuelRuns(\f.source_checkBlockTele(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)ms)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s2 /\
   ALL(\q.source_frame 0(cv_type(FST q)))qs /\ source_fuelRuns
    (\f.source_checkBlockTeles(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)rest)qs`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TELES_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)next /\ source_fuelRuns
   (\f.source_checkBlockAgree(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)(FST q)(SND q)qs)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_AGREE_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `?f.
   source_checkBlockTele(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)ms=INR q /\
   source_checkBlockTeles(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)rest=INR qs /\
   source_checkBlockAgree(source_pureKnot mode f)(source_flattenEnv before)(source_bs_nP p)(FST q)(SND q)qs=INR T`
   (X_CHOOSE_TAC `f:num`) THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_TELE_MONOTONE;SOURCE_ORIGINAL_BLOCK_TELES_MONOTONE;
      SOURCE_ORIGINAL_BLOCK_AGREE_MONOTONE];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkBlockInds(source_pureKnot mode f)(source_flattenEnv before)p isRec=
   INR(source_consBlockInds p1 isRec cvs 0(source_flattenEnv before),cvs,p1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CHECK_BLOCK_INDS;SOURCE_BIND_INR;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  SUBGOAL_THEN `source_flattenEnv(source_indexedEnv out)=
   source_consBlockInds p1 isRec cvs 0(source_flattenEnv before)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL;SOURCE_INDEXED_MAKE_ENV] THEN
    MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS_TABLES];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv out)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv out))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_STRUCTURAL_SCOPES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL;SOURCE_INDEXED_MAKE_ENV;
    SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES;ALL;ALL_MAP;o_DEF] THEN
  ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE;SOURCE_CACHED_FLUSH_OK]);;
let source_actual_cached_former_install_theorems=[
 "SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL",SOURCE_INDEXED_CONS_BLOCK_INDS_CANONICAL;
 "SOURCE_ACTUAL_CACHED_BLOCK_INDS_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_INDS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FORMER INSTALL VERIFIED] %s\n%!" name)source_actual_cached_former_install_theorems;;
