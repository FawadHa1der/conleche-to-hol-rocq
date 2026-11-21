(* Accepted block execution supplies finite recorded derivations for both
   its own constructor rows and every actual outside-class seed. *)
open Con_leche;;
open Source_block_seed_run;;
open Source_block_pass_positivity;;
open Source_checked_prefix_context;;
open Source_positivity_instantiated_root_records;;
open Source_positivity_seed_counts;;
open Source_positivity_instantiated_seeds;;
open Source_positivity_recorded_ctor_rows;;
let SOURCE_BLOCK_PASS_INST_FORESTS = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
      (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    source_posInstRootRecords r(source_flattenEnv(source_passEnv q))ctx holes(source_passCtors q)(source_passTable q) /\
    ALL(\seed. source_posInstKeyRecord r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)(FST seed))
      (source_classSeeds ctx holes(source_passClasses q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_posInstRecordedCache r(source_flattenEnv(source_passEnv q))ctx before /\
    source_posInstRootRecords r(source_flattenEnv(source_passEnv q))ctx holes(source_passCtors q)(source_stateCtorNfs before)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_INST_ROOT_RECORDS THEN
    MAP_EVERY EXISTS_TAC[`Env_find(source_flattenEnv(source_passEnv q))`;`source_passShape q`;`source_passFormers q`;
      `source_passKinds q`;`source_passNormals q`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_classSeeds ctx holes(source_passClasses q)`;`r:source_calls`;
    `source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`before:source_nest_state`;`after:source_nest_state`]
    SOURCE_POS_INST_SEEDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_CLASS_SEED_COUNTS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_passShape q`;
      `source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH;LE_REFL];ALL_TAC] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_POS_INST_ROOT_RECORDS_MONO THEN EXISTS_TAC `source_stateCtorNfs before` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_POS_NODES_IN_MEM THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`[]:source_pos_tree list`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_instantiated_pass_theorems=["SOURCE_BLOCK_PASS_INST_FORESTS",SOURCE_BLOCK_PASS_INST_FORESTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED PASS VERIFIED] %s\n%!" name)source_positivity_instantiated_pass_theorems;;
