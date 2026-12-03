(* K.53 compares at the earlier major-opener frame. Its actual scope
   guard transports those same parameter readings through later generated
   field and recursive-argument binders, via the dropped valuation. *)
open Con_leche;;
open Source_target_class_fitted_readings;;
open Source_recursive_frame_access;;
let SOURCE_RETAINED_LIST_READING_DROP = prove
 (`!S cval env phi d extra es rho. ALL(source_frame d)es ==>
   MAP(\a. interp S cval env(source_readAt(d+extra)a)phi rho)es=
   MAP(\a. interp S cval env(source_readAt d a)phi(source_dropFrame extra rho))es`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_RETAINED_READING_DROP THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_TARGET_CLASS_EXTENDED_READINGS = prove
 (`!S cval env phi r rho p pfvs cvs us xs ls ys D m n cv caps base extra.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra rho) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls ys=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   ALL(source_frame(LENGTH pfvs))xs /\ ALL(source_frame(LENGTH pfvs))ys /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys) ==>
   Level_substFn phi(source_lfpLparams D)us=Level_substFn phi(source_lfpLparams D)ls /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)xs=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))xs`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_RETAINED_LIST_READING_DROP THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi rho)ys=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list))a)phi(source_dropFrame extra rho))ys`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_RETAINED_LIST_READING_DROP THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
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
let source_target_class_extended_readings_theorems=[
 "SOURCE_RETAINED_LIST_READING_DROP",SOURCE_RETAINED_LIST_READING_DROP;
 "SOURCE_TARGET_CLASS_EXTENDED_READINGS",SOURCE_TARGET_CLASS_EXTENDED_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET CLASS EXTENDED READINGS VERIFIED] %s\n%!" name)source_target_class_extended_readings_theorems;;
