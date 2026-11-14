(* Complete accepted block-pass table closure, including the subsequent
   outside-class seed traversal. No separate normal-table premise remains. *)
open Con_leche;;
open Source_normal_pass_scope;;
open Source_block_seed_run;;
open Source_class_seed_frames;;
open Source_range_seed_state;;
open Source_range_block_state;;
let SOURCE_BLOCK_PASS_RANGE_TABLE = prove
 (`!r fe p isRec q. source_envScoped(source_flattenEnv fe) /\
   source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\nf. source_fvarRange(source_nfType nf)<=source_bs_nP(source_passShape q))(source_passTable q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP(source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfsRange(source_bs_nP(source_passShape q))before` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_RANGE_TABLE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_flattenEnv(source_passEnv q)`;
     `source_passFormers q`;`source_passCtors q`;`source_passKinds q`;`source_passNormals q`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfsRange(source_ctxNumParams ctx)after` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEEDS_RANGE_STATE THEN
    MAP_EVERY EXISTS_TAC[`source_classSeeds ctx holes(source_passClasses q)`;`r:source_calls`;
      `source_flattenEnv(source_passEnv q)`;`source_flattenEnv(source_passEnv q)`;`before:source_nest_state`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];
      MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
        `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_CONTEXT_PARAMETER_RANGE) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_BLOCK_CLASS_SEEDS_FRAMED THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_flattenEnv(source_passEnv q)`;
        `source_passShape q`;`source_passFormers q`;`source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `source_nfsRange(source_ctxNumParams ctx)after` THEN ASM_REWRITE_TAC[SOURCE_NFS_RANGE]);;
let source_range_pass_state_theorems=[
 "SOURCE_BLOCK_PASS_RANGE_TABLE",SOURCE_BLOCK_PASS_RANGE_TABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE PASS STATE VERIFIED] %s\n%!" name)source_range_pass_state_theorems;;
