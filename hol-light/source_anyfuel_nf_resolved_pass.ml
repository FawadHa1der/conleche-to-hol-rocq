(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_class_argument_resolution;;
open Source_anyfuel_prefix;;
open Source_block_bindings;;
open Source_block_context_resolution;;
open Source_block_crest;;
open Source_block_pass_positivity;;
open Source_block_seed_run;;
open Source_block_telescope;;
open Source_class_seed_resolution;;
open Source_knot;;
open Source_nest_records;;
open Source_nest_root;;
open Source_nf_resolved_pass;;
open Source_nf_resolved_record;;
open Source_nf_resolved_root;;
open Source_pass_former_resolution;;
open Source_pass_parameter_bindings;;
open Source_record_property;;
open Source_resolution_block_store;;

let SOURCE_ANYFUEL_BLOCK_PASS_NFS_RESOLVED = prove
 (`!mode anyFuel fe p isRec q.
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_projectionNames(source_flattenEnv(source_passEnv q)) /\
   source_resolutionCalls(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))(source_pureKnot mode anyFuel) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q ==>
   ALL(source_nfResolved(source_flattenEnv(source_passEnv q)))(source_passTable q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
   (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_storedResolved(source_flattenEnv(source_passEnv q))(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_STORED_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_FORMER_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
   ALL(source_resolved(source_flattenEnv(source_passEnv q)))(source_ctxNames ctx) /\
   ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(APPEND(source_ctxParams ctx)holes)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_SELF_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_passShape q`;`source_passFormers q`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_constsResolve(source_flattenEnv(source_passEnv q))(cv_type(FST ca))))(source_passCtors q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_CTOR_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))before` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_NFS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`Env_find(source_flattenEnv(source_passEnv q))`;`source_passShape q`;`source_passFormers q`;
      `source_passCtors q`;`source_passKinds q`;`source_passNormals q`;`ctx:source_nest_ctx`;`holes:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
     SOURCE_PASS_PARAMETER_BINDINGS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_bs_nP(source_passShape q)=LENGTH(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_blockNestCtx(source_passShape q)(source_passFormers q)
       (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes)`) THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CTXPARAMS] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(source_constsResolve(source_flattenEnv(source_passEnv q)))(source_majorArgs m))(source_passClasses q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_BLOCK_CLASS_ARGS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`mode:source_mode`;`anyFuel:num`;`source_ctxParams ctx`;`source_passShape q`;`source_passCtors q`;`source_passReading q`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[ALL_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))after` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEEDS_NFS_RESOLVED THEN MAP_EVERY EXISTS_TAC
     [`source_classSeeds ctx holes(source_passClasses q)`;`source_pureKnot mode anyFuel`;`ctx:source_nest_ctx`;`before:source_nest_state`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[ALL_APPEND];MATCH_MP_TAC SOURCE_CLASS_SEEDS_RESOLVED THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `source_nfAll(source_nfResolved(source_flattenEnv(source_passEnv q)))after` THEN
  REWRITE_TAC[SOURCE_NF_ALL]);;
let source_anyfuel_nf_resolved_pass_theorems=[
 "SOURCE_ANYFUEL_BLOCK_PASS_NFS_RESOLVED",SOURCE_ANYFUEL_BLOCK_PASS_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_nf_resolved_pass_theorems;;
