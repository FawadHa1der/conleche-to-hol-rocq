(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_class_argument_resolution;;
open Source_anyfuel_prefix;;
open Source_block_bindings;;
open Source_block_context_resolution;;
open Source_block_seed_run;;
open Source_block_telescope;;
open Source_knot;;
open Source_nest_records;;
open Source_pass_former_resolution;;
open Source_pass_parameter_bindings;;
open Source_resolution_block_store;;

let SOURCE_ANYFUEL_BLOCK_PASS_CLASS_ARGS_RESOLVED = prove
 (`!mode anyFuel fe p isRec q.
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_projectionNames(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q ==>
   source_checkBlockClasses(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))(source_passShape q)
    (source_passParams q)(source_passCtors q)=INR(source_passReading q,source_passClasses q) /\
   ALL(\m. ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(source_majorArgs m))(source_passClasses q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
   (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_STORED_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_FORMER_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_flattenEnv(source_passEnv q)`;`source_passShape q`;`source_passFormers q`;
     `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_NEST_SELF_RESOLVED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
     SOURCE_PASS_PARAMETER_BINDINGS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_bs_nP(source_passShape q)=LENGTH(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_blockNestCtx(source_passShape q)(source_passFormers q)
       (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes)`) THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CTXPARAMS] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ANYFUEL_BLOCK_CLASS_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC
   [`mode:source_mode`;`anyFuel:num`;`source_ctxParams ctx`;`source_passShape q`;`source_passCtors q`;`source_passReading q`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[ALL_APPEND]);;
let source_anyfuel_pass_class_resolution_theorems=[
 "SOURCE_ANYFUEL_BLOCK_PASS_CLASS_ARGS_RESOLVED",SOURCE_ANYFUEL_BLOCK_PASS_CLASS_ARGS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_pass_class_resolution_theorems;;
