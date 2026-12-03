(* The executed class comparison synchronizes both universe substitutions
   before fitted parameter equality is used. Each side may initially be
   fitted at its own actual universe instance. *)
open Con_leche;;
open Source_stored_parameter_equality;;
open Source_target_class_weak;;
open Source_parameters;;
let SOURCE_TARGET_CLASS_FITTED_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys) ==>
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)ls /\
   MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH pfvs)a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `rho:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_WEAK) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)ls` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_EQUIV_SUBST_FUNCTION THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_PARAMETER_WEAK_EQUAL THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`Level_substFn phi(source_lfpLparams D)us`;`base:num->V`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[ASSUME `Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)ls`] THEN
  FIRST_ASSUM ACCEPT_TAC);;
let source_target_class_fitted_readings_theorems=["SOURCE_TARGET_CLASS_FITTED_READINGS",SOURCE_TARGET_CLASS_FITTED_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET CLASS FITTED READINGS VERIFIED] %s\n%!" name)source_target_class_fitted_readings_theorems;;
