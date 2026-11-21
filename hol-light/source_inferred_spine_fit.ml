(* The checked argument certificates imply fit even when the application
   itself evaluates to the proof point. Equality is used only on types. *)
open Con_leche;;
open Source_inferred_spine_certificate;;
open Source_iota_fit;;
open Source_semantic_services;;
let SOURCE_INFERRED_SPINE_FIT = prove
 (`!args S cval mode env phi d Gamma rho ty.
   (!fuel. source_callsSound S cval env phi(source_pureKnot mode fuel)) /\
   GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho ty /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   GradedDenoted S cval env(source_readAt d ty)phi rho /\
   source_inferredSpineCert args mode env d ty ==>
   source_iotaFit args S cval env phi d rho ty`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INFERRED_SPINE_CERT;SOURCE_IOTA_FIT;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ty=EForall A B` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho A` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IOTA_GOOD_DOMAIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_fullClaim S cval env phi d h ta /\ source_defeqClaim S cval env phi d ta A`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CALLS_SOUND];
      MATCH_MP_TAC SOURCE_INFER_ARGUMENT_SOUND THEN
      MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`h:kexpr`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND]];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d h)phi rho /\
    st_mem S(interp S cval env(source_readAt d h)phi rho)(interp S cval env(source_readAt d A)phi rho)`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_ARGUMENT_TYPED THEN MAP_EVERY EXISTS_TAC[`ta:kexpr`;`Gamma:kexpr list`] THEN
    ASM_MESON_TAC[SOURCE_IOTA_GOOD;SOURCE_IOTA_DOMAIN_GRADED];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`A:kexpr`;`B:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`mode:source_mode`;`Gamma:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD_RESIDUAL;SOURCE_IOTA_RESIDUAL_GRADED;SOURCE_IOTA_GOOD]);;
let SOURCE_NAMED_INFERENCE_FIT = prove
 (`!S cval mode env phi d Gamma rho n us ci args ty tail.
   (!fuel. source_callsSound S cval env phi(source_pureKnot mode fuel)) /\
   Env_find env n=SOME ci /\
   source_instPisWith args(source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=SOME tail /\
   source_spineInferred mode env d(mkAppN(EConst n us)args)ty /\
   GSat S cval env Gamma phi rho /\
   source_iotaGood S cval env phi d Gamma rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))) /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   GradedDenoted S cval env(source_readAt d
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci))))phi rho ==>
   source_iotaFit args S cval env phi d rho
    (source_instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFERRED_SPINE_FIT THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`Gamma:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NAMED_INFERRED_SPINE_CERTIFICATE THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`ty:kexpr`;`tail:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_inferred_spine_fit_theorems=[
 "SOURCE_INFERRED_SPINE_FIT",SOURCE_INFERRED_SPINE_FIT;
 "SOURCE_NAMED_INFERENCE_FIT",SOURCE_NAMED_INFERENCE_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INFERRED SPINE FIT VERIFIED] %s\n%!" name)source_inferred_spine_fit_theorems;;
