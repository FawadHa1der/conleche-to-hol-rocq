(* Actual restored hole comparison uses the owner's fitted saved key.
   Closed stored parameter domains move that key to the graph base before
   the source equality check synchronizes class levels and parameters. *)
open Con_leche;;
open Source_target_class_fitted_readings;;
open Source_restored_call_parameters;;
open Source_stored_parameter_any_base;;
let SOURCE_RESTORED_HOLE_CLASS_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base f leaf slot ty holeName holeLevels saved savedBase indices.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi rho /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)xs) /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   LENGTH saved=LENGTH ys /\ LENGTH saved=LENGTH(source_lfpParams D) /\
   source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)holeLevels)
    (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)saved)savedBase) /\
   getAppFn leaf=EFVar slot ty /\ f slot=SOME(mkAppN(EConst holeName holeLevels)saved) /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst n ls)
    (APPEND(MAP source_eraseFVarTys ys)(MAP source_eraseFVarTys indices)) ==>
   holeName=n /\
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)holeLevels /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)saved`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `LENGTH(pfvs:kexpr list)`;`f:num->kexpr option`;`leaf:kexpr`;`slot:num`;`ty:kexpr`;`holeName:kname`;
   `holeLevels:klevel list`;`saved:kexpr list`;`n:kname`;`ls:klevel list`;`ys:kexpr list`;`indices:kexpr list`]
   SOURCE_RESTORED_HOLE_CALL_PARAMETERS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `Level_substFn phi(source_lfpLparams D)holeLevels`;`savedBase:num->V`;`base:num->V`;
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)saved`]
   SOURCE_LFP_OWN_PARAMETER_FRAME_BASE) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH_MAP] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ASSUME `(holeLevels:klevel list)=ls`;
   ASSUME `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)saved=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)ys`]) THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `rho:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ys:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `base:num->V`]SOURCE_TARGET_CLASS_FITTED_READINGS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `(holeLevels:klevel list)=ls`] THEN FIRST_ASSUM ACCEPT_TAC;
   TRANS_TAC EQ_TRANS `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi rho)ys` THEN
   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]]);;
let source_restored_hole_class_readings_theorems=["SOURCE_RESTORED_HOLE_CLASS_READINGS",SOURCE_RESTORED_HOLE_CLASS_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED HOLE CLASS READINGS VERIFIED] %s\n%!" name)source_restored_hole_class_readings_theorems;;
