(* The actual inference and definitional-equality calls in class parameter
   comparison yield equality away from the proof point. The common fitted
   parameter telescope will remove that final proof-point qualification. *)
open Con_leche;;
open Source_target_parameter_good;;
open Source_target_parameter_runs;;
open Source_comparison_values;;
let SOURCE_INFERRED_COMPARISON_WEAK = prove
 (`!S cval env phi r d Gamma rho a b ta tb.
   source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   source_iotaGood S cval env phi d Gamma rho a /\ source_iotaGood S cval env phi d Gamma rho b /\
   source_call_infer r env d a=INR ta /\ source_call_infer r env d b=INR tb /\
   source_call_defeq r env d a b=INR T ==>
   source_weakEq S(interp S cval env(source_readAt d a)phi rho)(interp S cval env(source_readAt d b)phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullClaim S cval env phi d a ta /\ source_fullClaim S cval env phi d b tb /\
    source_defeqClaim S cval env phi d a b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `a:kexpr`;`ta:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_FULL_AT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `b:kexpr`;`tb:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_FULL_AT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_WEAK_EQ] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEFEQ_AT THEN
  EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_TARGET_PARAMETER_WEAK = prove
 (`!S cval env phi r rho pfvs cvs ks a b.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\
   ALL(\cv. cv_lparams cv=ks /\ source_closedWithParams ks(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetParameterCheck r env(LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list))(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))pfvs a b ==>
   source_weakEq S(interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)
    (interp S cval env(source_readAt(LENGTH pfvs)b)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange a<=LENGTH(pfvs:kexpr list) /\ source_bvarBound a=0 /\
    source_fvarRange b<=LENGTH pfvs /\ source_bvarBound b=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TARGET_PARAMETER_CHECK];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `pfvs:kexpr list`;`cvs:constant_val list`;`ks:kname list`;`a:kexpr`]SOURCE_TARGET_PARAMETER_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `pfvs:kexpr list`;`cvs:constant_val list`;`ks:kname list`;`b:kexpr`]SOURCE_TARGET_PARAMETER_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`a:kexpr`;`MAP cv_name cvs`;`MAP LParam ks`;`MAP cv_type cvs`;`pfvs:kexpr list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_TARGET_PARAMETER_READING) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`b:kexpr`;`MAP cv_name cvs`;`MAP LParam ks`;`MAP cv_type cvs`;`pfvs:kexpr list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_TARGET_PARAMETER_READING) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_targetParameterCheck r env(LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list))(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))pfvs a b` THEN
  REWRITE_TAC[SOURCE_TARGET_PARAMETER_CHECK] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `tb:kexpr` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_WEAK_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `LENGTH(pfvs:kexpr list)+LENGTH(cvs:constant_val list)`;`source_variableContext(APPEND pfvs(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))`;`source_consValues(source_targetFormerValues S cval env phi(MAP LParam ks)(MAP cv_name cvs))rho`;`(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))(source_targetCanonParams pfvs a)`;
    `(source_targetAbs(MAP cv_name cvs)(MAP LParam ks)(source_targetHoles(MAP cv_type cvs)(LENGTH pfvs)))(source_targetCanonParams pfvs b)`;`ta:kexpr`;`tb:kexpr`]SOURCE_INFERRED_COMPARISON_WEAK) THEN
  ASM_REWRITE_TAC[]);;
let source_target_parameter_weak_theorems=[
 "SOURCE_INFERRED_COMPARISON_WEAK",SOURCE_INFERRED_COMPARISON_WEAK;
 "SOURCE_TARGET_PARAMETER_WEAK",SOURCE_TARGET_PARAMETER_WEAK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET PARAMETER WEAK VERIFIED] %s\n%!" name)source_target_parameter_weak_theorems;;
