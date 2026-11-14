(* The actual accepted block pass supplies the normal-table fact needed by
   generated recursor inputs; their original annotation closure is derived. *)
open Con_leche;;
open Source_generator_input_runs;;
open Source_accepted_generation_closure;;
open Source_normal_pass_state;;
let SOURCE_PASS_GENERATOR_CLOSED = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_generationClosed g /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk r env2(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))env2)g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env2:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
    `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
    `out:(constant_val#source_target_major#kexpr list)list`]SOURCE_GEN_REC_INPUT_RUNS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_GENERATOR_CLOSED THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`env1:kenv`;`env2:kenv`;`rawp:source_block_shape`;
    `source_passShape q`;`isRec:bool`;`source_passFormers q`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`source_passReading q`;`source_passClasses q`;`source_genClasses g`;
    `source_passTable q`;`source_genFormerTys g`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CLOSED_TABLE) THEN
  ASM_REWRITE_TAC[]);;
let source_pass_generator_closure_theorems=[
 "SOURCE_PASS_GENERATOR_CLOSED",SOURCE_PASS_GENERATOR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PASS GENERATOR CLOSURE VERIFIED] %s\n%!" name)source_pass_generator_closure_theorems;;
