(* Actual comparison checks bound both argument lists. Those checks alone
   transport their readings through later binders; annotation frames are
   not extra semantic premises. *)
open Con_leche;;
open Source_syntax;;
open Source_target_parameter_runs;;
open Source_target_class_fitted_readings;;
open Source_recursive_frame_shift;;
let SOURCE_TARGET_CHECKS_BOTH_BOUNDS = prove
 (`!xs ys r env d absM pfvs.
   ALL2(source_targetParameterCheck r env d absM pfvs)xs ys ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))xs /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
  REWRITE_TAC[ALL2;ALL;SOURCE_TARGET_PARAMETER_CHECK] THEN ASM_MESON_TAC[]);;
let SOURCE_TARGET_CLASS_BOTH_BOUNDS = prove
 (`!r env p tys pfvs us xs ls ys.
   source_targetClassMatch r env p tys pfvs us xs ls ys=INR T ==>
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))xs /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=LENGTH(pfvs:kexpr list))ys`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
    `us:klevel list`;`xs:kexpr list`;`ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_CHECKS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_TARGET_CHECKS_BOTH_BOUNDS]);;
let SOURCE_BOUNDED_READING_DROP = prove
 (`!S cval env phi d extra e rho. source_bvarBound e=0 /\ source_fvarRange e<=d ==>
   interp S cval env(source_readAt(d+extra)e)phi rho=
   interp S cval env(source_readAt d e)phi(source_dropFrame extra rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;INTERP_LIFTN;SOURCE_DROP_FRAME_SHIFT]);;
let SOURCE_BOUNDED_LIST_READING_DROP = prove
 (`!S cval env phi d extra es rho. ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=d)es ==>
   MAP(\a. interp S cval env(source_readAt(d+extra)a)phi rho)es=
   MAP(\a. interp S cval env(source_readAt d a)phi(source_dropFrame extra rho))es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_BOUNDED_READING_DROP THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_TARGET_CLASS_BOUNDED_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base extra.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra rho) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys) ==>
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)ls /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`MAP cv_type(cvs:constant_val list)`;`pfvs:kexpr list`;
   `us:klevel list`;`xs:kexpr list`;`ls:klevel list`;`ys:kexpr list`]SOURCE_TARGET_CLASS_BOTH_BOUNDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))xs`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_BOUNDED_LIST_READING_DROP THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))ys`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_BOUNDED_LIST_READING_DROP THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `source_dropFrame extra rho`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ys:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `base:num->V`]SOURCE_TARGET_CLASS_FITTED_READINGS) THEN
  REWRITE_TAC[GSYM(ASSUME
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))xs`);
   GSYM(ASSUME
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))ys`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_target_class_bounded_readings_theorems=[
 "SOURCE_TARGET_CHECKS_BOTH_BOUNDS",SOURCE_TARGET_CHECKS_BOTH_BOUNDS;
 "SOURCE_TARGET_CLASS_BOTH_BOUNDS",SOURCE_TARGET_CLASS_BOTH_BOUNDS;
 "SOURCE_BOUNDED_READING_DROP",SOURCE_BOUNDED_READING_DROP;
 "SOURCE_BOUNDED_LIST_READING_DROP",SOURCE_BOUNDED_LIST_READING_DROP;
 "SOURCE_TARGET_CLASS_BOUNDED_READINGS",SOURCE_TARGET_CLASS_BOUNDED_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET CLASS BOUNDED READINGS VERIFIED] %s\n%!" name)source_target_class_bounded_readings_theorems;;
