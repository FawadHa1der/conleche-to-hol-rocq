(* Executed class comparison and the true restored key readings establish
   semantic compatibility. The occurrence's lower frame is retained and
   only its interpreted parameter prefix is identified. *)
open Con_leche;;
open Source_target_class_bounded_readings;;
open Source_restored_parameter_values;;
open Source_class_frame_compatibility;;
open Source_stored_group_relation;;
let SOURCE_RESTORED_KEY_CLASS_COMPATIBLE = prove
 (`!S cval env phi r target p pfvs cvs us xs ls ds D m n cv caps base extra f hi reference
   count data levels classParams member c classBase.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls(MAP(source_replaceFVars f)ds)=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds) /\
   ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds /\
   source_partialImages S cval env phi f hi(LENGTH(pfvs:kexpr list)+extra)reference target /\
   c<count /\ data c=D /\ member c=m /\ levels c=Level_substFn phi(source_lfpLparams D)us /\
   classParams c=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs)classBase /\
   LENGTH xs=LENGTH(source_lfpParams D) ==>
   source_classCompatible count data levels classParams member D(Level_substFn phi(source_lfpLparams D)ls)
    (source_groupKeyFrame S cval env phi hi ds reference)m c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds=
    MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)(MAP(source_replaceFVars f)ds)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORED_PARAMETER_VALUES THEN EXISTS_TAC `f:num->kexpr option` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `target:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
    `ls:klevel list`;`MAP(source_replaceFVars f)(ds:kexpr list)`;`D:source_lfp_datum`;`m:num`;`n:kname`;
    `cv:constant_val`;`caps:ind_caps`;`base:num->V`;`extra:num`]SOURCE_TARGET_CLASS_BOUNDED_READINGS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds=
      MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)(MAP(source_replaceFVars f)ds)`)] THEN
    FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [TRANS_TAC EQ_TRANS `Level_substFn phi(source_lfpLparams D)(us:klevel list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS;SOURCE_GROUP_KEY_FRAME] THEN
    MAP_EVERY EXISTS_TAC[`MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)(xs:kexpr list)`;
      `classBase:num->V`;`source_dropFrame hi reference`] THEN
    REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];FIRST_ASSUM ACCEPT_TAC;
     AP_THM_TAC THEN AP_TERM_TAC THEN
     TRANS_TAC EQ_TRANS `MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)(MAP(source_replaceFVars f)(ds:kexpr list))` THEN
     CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]]]);;
let source_restored_key_class_compatibility_theorems=["SOURCE_RESTORED_KEY_CLASS_COMPATIBLE",SOURCE_RESTORED_KEY_CLASS_COMPATIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED KEY CLASS COMPATIBILITY VERIFIED] %s\n%!" name)source_restored_key_class_compatibility_theorems;;
