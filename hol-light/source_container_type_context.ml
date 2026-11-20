(* Executed former instantiation and group growth retain the field's
   actual semantic annotation context, including arbitrary parameters. *)
open Con_leche;;
open Source_container_type_frames;;
open Source_iota_fit;;
let SOURCE_INST_PIS_IOTA_CONTEXT = prove
 (`!args S cval env phi d Gamma rho e tail. ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   source_iotaGood S cval env phi d Gamma rho e /\ source_instPisWith args e=SOME tail ==>
   source_iotaGood S cval env phi d Gamma rho tail`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`Gamma:kexpr list`;`rho:num->V`;`source_inst1 h 0 a1`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_IOTA_GOOD_RESIDUAL THEN EXISTS_TAC `a0:kexpr` THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_INST_TYPE_IOTA_CONTEXT = prove
 (`!ctx env hi key ni ty S cval phi d Gamma rho.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH Gamma=d /\
   ALL(source_iotaGood S cval env phi d Gamma rho)(source_keyArgs key) /\
   source_nestInstType ctx hi key=INR(ni,ty) ==> source_iotaGood S cval env phi d Gamma rho ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_INST_TYPE] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_UNWRAP;SOURCE_BIND_INL;SOURCE_FAIL;distinctness "sum"]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum";PAIR_EQ] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_INST_PIS_IOTA_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`source_keyArgs key`;`source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_frame d(source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`env:kenv`;`source_keyName key`;`CIIndAll a0 a1`;`d:num`;`source_keyLevels key`]SOURCE_STORED_TYPE_FRAME) THEN
    ASM_REWRITE_TAC[toConstantVal] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams a0)(source_keyLevels key)(cv_type a0))=0` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LEVELS_RANGE] THEN MP_TAC(SPEC `env:kenv` SOURCE_SCOPE_DECLARATION) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`source_keyName key`;`CIIndAll a0 a1`]) THEN
    ASM_REWRITE_TAC[toConstantVal;SOURCE_CLOSED_WITH_PARAMS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `a0:constant_val=x`]) THEN
  ASM_SIMP_TAC[SOURCE_IOTA_GOOD;SOURCE_CTXOKS;SOURCE_LEAVESGR;SOURCE_ZERO_RANGE_LEAVES;MEM]);;
let SOURCE_NEST_GROW_GROUP_IOTA_CONTEXT = prove
 (`!names ctx env hi us ds grp out S cval phi d Gamma rho.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH Gamma=d /\
   ALL(source_iotaGood S cval env phi d Gamma rho)ds /\
   ALL(\p. source_iotaGood S cval env phi d Gamma rho(SND p))grp /\
   source_nestGrowGroup ctx hi us ds names grp=INR out ==>
   ALL(\p. source_iotaGood S cval env phi d Gamma rho(SND p))out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROW_GROUP;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROW_GROUP;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `APPEND(grp:(kname#kexpr)list)[(h:kname,SND(x:num#kexpr))]`] THEN
  ASM_REWRITE_TAC[ALL_APPEND;ALL;SND] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`SourceNestKey h us ds`;
    `FST(x:num#kexpr)`;`SND(x:num#kexpr)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_NEST_INST_TYPE_IOTA_CONTEXT) THEN
  ASM_REWRITE_TAC[SOURCE_KEYARGS;PAIR]);;
let source_container_type_context_theorems=[
 "SOURCE_INST_PIS_IOTA_CONTEXT",SOURCE_INST_PIS_IOTA_CONTEXT;
 "SOURCE_NEST_INST_TYPE_IOTA_CONTEXT",SOURCE_NEST_INST_TYPE_IOTA_CONTEXT;
 "SOURCE_NEST_GROW_GROUP_IOTA_CONTEXT",SOURCE_NEST_GROW_GROUP_IOTA_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER TYPE CONTEXT VERIFIED] %s\n%!" name)source_container_type_context_theorems;;
