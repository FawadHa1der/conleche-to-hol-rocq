(* Executed argument certificates preserve the complete semantic type and
   annotated source context of the residual used by the index comparison. *)
open Con_leche;;
open Source_type_former;;
open Source_declared_inference_fit;;
open Source_semantic_services;;
let SOURCE_FITTED_RESIDUAL_TYPE = prove
 (`!args S cval env phi d Gamma rho ty.
   source_iotaFit args S cval env phi d rho ty /\
   source_iotaGood S cval env phi d Gamma rho ty /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   source_gradedTy S cval env phi rho(source_readAt d ty) ==>
   ?residual. source_piResidual args ty=SOME residual /\
    source_iotaGood S cval env phi d Gamma rho residual /\
    source_gradedTy S cval env phi rho(source_readAt d residual)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `ty:kexpr` THEN
    ASM_REWRITE_TAC[SOURCE_PI_RESIDUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_FIT;ALL] THEN STRIP_TAC THEN
  SUBST_ALL_TAC(ASSUME `ty=EForall A B`) THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho(source_inst1 h 0 B) /\
    source_gradedTy S cval env phi rho(source_readAt d(source_inst1 h 0 B))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_IOTA_GOOD_RESIDUAL THEN EXISTS_TAC `A:kexpr` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_FORMER_RESIDUAL_TYPE THEN MAP_EVERY EXISTS_TAC[`Gamma:kexpr list`;`A:kexpr`] THEN
      ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`Gamma:kexpr list`;`rho:num->V`;`source_inst1 h 0 B`]) THEN
  ASM_REWRITE_TAC[SOURCE_PI_RESIDUAL]);;
let SOURCE_DECLARED_CERTIFIED_RESIDUAL = prove
 (`!S cval env phi d Gamma rho r n ci us args.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   Env_find env n=SOME ci /\
   source_closedWithParams(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci)) /\
   LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   source_iotaCertsFull args r env d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=INR T ==>
   ?residual. source_piResidual args(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=SOME residual /\
    source_iotaGood S cval env phi d Gamma rho residual /\
    source_gradedTy S cval env phi rho(source_readAt d residual)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\
    GradedDenoted S cval env(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))phi rho`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DECLARED_TYPE_CONTEXT THEN EXISTS_TAC `n:kname` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FITTED_RESIDUAL_TYPE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_CERTIFIED_FIT THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `source_readAt d(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=
    instL(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))` SUBST1_TAC THENL
   [SUBGOAL_THEN `source_fvarRange(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=0`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INSTANTIATE_CLOSED];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS] THEN
    MATCH_MP_TAC SOURCE_INSTANTIATE_LEVELS_LEGACY THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`ci:constant_info`;
    `phi:kname->num`;`rho:num->V`;`us:klevel list`]GEM_TYPE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_fitted_residual_type_theorems=["SOURCE_FITTED_RESIDUAL_TYPE",SOURCE_FITTED_RESIDUAL_TYPE;
 "SOURCE_DECLARED_CERTIFIED_RESIDUAL",SOURCE_DECLARED_CERTIFIED_RESIDUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED RESIDUAL TYPE VERIFIED] %s\n%!" name)source_fitted_residual_type_theorems;;
