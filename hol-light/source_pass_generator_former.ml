(* The generated class former is the actual accepted declaration instance
   for both current members and earlier containers. *)
open Con_leche;;
open Source_pass_major_indices;;
open Source_pass_major_levels;;
open Source_generator_own_former;;
let SOURCE_PASS_GENERATOR_FORMER_INSTANCE = prove
 (`!r fe p isRec q np g c cv caps.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   c<LENGTH(source_genClasses g) /\ Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) ==>
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
    (source_majorLevels major)(cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_GENERATOR_OUTSIDE_FORMER THEN
    MAP_EVERY EXISTS_TAC[`source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
      `source_passFormers q`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_getDefault(source_genClasses g)c source_defaultMajor`;`np:num`;`i:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_PASS_OWN_FORMER_INDEX) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=
    SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
      (source_getDefault(source_genClasses g)c source_defaultMajor)` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=source_blockLps(source_passShape q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_OWN_FORMER_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`np:num`;
      `i:num`;`source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATOR_OWN_INSTANCE THEN
  MAP_EVERY EXISTS_TAC[`source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `source_passFormers q`;`i:num`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)
    (source_getDefault(source_genClasses g)c source_defaultMajor)` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN MESON_TAC[]);;
let source_pass_generator_former_theorems=[
 "SOURCE_PASS_GENERATOR_FORMER_INSTANCE",SOURCE_PASS_GENERATOR_FORMER_INSTANCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS GENERATOR FORMER VERIFIED] %s\n%!" name)source_pass_generator_former_theorems;;
