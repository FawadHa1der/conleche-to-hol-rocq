(* Restored true-key semantics and the actual executed comparison jointly
   establish the exact tagged relation. Frame compatibility alone is not
   used to select a class or its normalized constructor record. *)
open Con_leche;;
open Source_restored_key_class_compatibility;;
open Source_checked_class_tag;;
let SOURCE_RESTORED_KEY_CHECKED_TAG = prove
 (`!S cval env phi r target p pfvs cvs us xs ls ds D m n cv caps base extra hi reference
   count data levels classParams member c classBase ctx prog majors idx y.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    base(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds) /\
   ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds /\
   source_partialImages S cval env phi(source_nestHoleImg ctx prog)hi(LENGTH(pfvs:kexpr list)+extra)reference target /\
   c<count /\ data c=D /\ member c=m /\ levels c=Level_substFn phi(source_lfpLparams D)us /\
   classParams c=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs)classBase /\
   LENGTH xs=LENGTH(source_lfpParams D) /\
   source_majorOpeners((majors:num->source_target_major)c)=pfvs /\ source_majorLevels((majors:num->source_target_major)c)=us /\ source_majorArgs((majors:num->source_target_major)c)=xs ==>
   source_checkedClassTag S count data levels classParams member r env p(MAP cv_type cvs)ctx prog ls ds majors
    D(Level_substFn phi(source_lfpLparams D)ls)(source_groupKeyFrame S cval env phi hi ds reference)m idx y
    (c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN EXISTS_TAC `c:num` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `target:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
     `ls:klevel list`;`ds:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
     `base:num->V`;`extra:num`;`source_nestHoleImg ctx prog`;`hi:num`;`reference:num->V`;`count:num`;
     `data:num->source_lfp_datum`;`levels:num->kname->num`;`classParams:num->num->V`;`member:num->num`;`c:num`;
     `classBase:num->V`]SOURCE_RESTORED_KEY_CLASS_COMPATIBLE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `source_majorOpeners((majors:num->source_target_major)c)=pfvs`;ASSUME `source_majorLevels((majors:num->source_target_major)c)=us`;
       ASSUME `source_majorArgs((majors:num->source_target_major)c)=xs`] THEN FIRST_ASSUM ACCEPT_TAC;REFL_TAC]]);;
let source_restored_key_checked_tag_theorems=["SOURCE_RESTORED_KEY_CHECKED_TAG",SOURCE_RESTORED_KEY_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED KEY CHECKED TAG VERIFIED] %s\n%!" name)source_restored_key_checked_tag_theorems;;
