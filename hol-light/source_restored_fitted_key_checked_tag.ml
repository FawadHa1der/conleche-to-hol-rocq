(* Fitted graph membership and the actual true-key context supply both
   semantic parameter fits needed by the executed class comparison. No
   separate fitted vector or equality of candidate and true frames is assumed. *)
open Con_leche;;
open Source_restored_key_checked_tag;;
open Source_parameter_key_context;;
open Source_stored_parameter_any_base;;
open Source_stored_group_relation;;
open Source_syntax;;
open Source_hole_spines;;
let SOURCE_RESTORED_FITTED_KEY_CHECKED_TAG = prove
 (`!S cval env phi r target p pfvs cvs us xs ls ds D m n cv caps extra hi reference
   count data levels classParams member c classBase ctx prog majors idx y vars.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\ source_boundVariables pfvs /\
   GSat S cval env(source_variableContext pfvs)phi(source_dropFrame extra target) /\ source_memberNames p=MAP cv_name cvs /\
   ALL(\cv. cv_lparams cv=source_blockLps p /\ source_closedWithParams(source_blockLps p)(cv_type cv) /\
     ?caps. Env_find env(cv_name cv)=SOME(CIIndAll cv caps))cvs /\
   source_targetClassMatch r env p(MAP cv_type cvs)pfvs us xs ls(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpParamSat S(data c)(levels c)(classParams c) /\
   source_lfpKeyContextAt S D env cval phi ls ds hi vars reference /\
   source_partialImages S cval env phi(source_nestHoleImg ctx prog)hi(LENGTH(pfvs:kexpr list)+extra)reference target /\
   c<count /\ data c=D /\ member c=m /\ levels c=Level_substFn phi(source_lfpLparams D)us /\
   classParams c=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs)classBase /\
   LENGTH xs=LENGTH(source_lfpParams D) /\
   source_majorOpeners((majors:num->source_target_major)c)=pfvs /\ source_majorLevels((majors:num->source_target_major)c)=us /\ source_majorArgs((majors:num->source_target_major)c)=xs ==>
   source_checkedClassTag S count data levels classParams member r env p(MAP cv_type cvs)ctx prog ls ds majors
    D(Level_substFn phi(source_lfpLparams D)ls)(source_groupKeyFrame S cval env phi hi ds reference)m idx y
    (c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_KEY_CONTEXT_AT]
   (ASSUME `source_lfpKeyContextAt S D env cval phi ls ds hi vars reference`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)(ds:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\a. source_frame hi a /\ source_knownVariables vars a /\
     GradedDenoted S cval env(source_readAt hi a)phi reference)ds`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ds:kexpr list)=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP(SPECL[`source_lfpParams D`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
     `Level_substFn phi(source_lfpLparams D)ls`;`reference:num->V`;
     `MAP(\a. interp S cval env(source_readAt hi a)phi reference)(ds:kexpr list)`]SOURCE_SPINE_FIT_LENGTH)
      (ASSUME `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
       reference(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds)`)) THEN
    REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_OWN_PARAMETER_FRAME_BASE THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`classBase:num->V`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(ASM_REWRITE_TAC[LENGTH_MAP]) THEN
    ACCEPT_TAC(REWRITE_RULE[ASSUME `(data:num->source_lfp_datum)c=D`;
     ASSUME `(levels:num->kname->num)c=Level_substFn phi(source_lfpLparams D)us`;
     ASSUME `(classParams:num->num->V)c=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(pfvs:kexpr list)+extra)a)phi target)xs)classBase`]
     (ASSUME `source_lfpParamSat S(data c)(levels c)((classParams:num->num->V)c)`));ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)ls)
    (\i. st_empty S)(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt hi a)phi reference)ds)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_OWN_PARAMETER_FRAME_BASE THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`source_dropFrame hi reference`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(ASM_REWRITE_TAC[LENGTH_MAP]) THEN
    ACCEPT_TAC(REWRITE_RULE[SOURCE_GROUP_KEY_FRAME](ASSUME
     `source_lfpParamSat S D(Level_substFn phi(source_lfpLparams D)ls)(source_groupKeyFrame S cval env phi hi ds reference)`));ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `target:num->V`;`p:source_block_shape`;`pfvs:kexpr list`;`cvs:constant_val list`;`us:klevel list`;`xs:kexpr list`;
   `ls:klevel list`;`ds:kexpr list`;`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `\i:num. st_empty S`;`extra:num`;`hi:num`;`reference:num->V`;`count:num`;`data:num->source_lfp_datum`;
   `levels:num->kname->num`;`classParams:num->num->V`;`member:num->num`;`c:num`;`classBase:num->V`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`majors:num->source_target_major`;`idx:V`;`y:V`]
   SOURCE_RESTORED_KEY_CHECKED_TAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_restored_fitted_key_checked_tag_theorems=["SOURCE_RESTORED_FITTED_KEY_CHECKED_TAG",SOURCE_RESTORED_FITTED_KEY_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED FITTED KEY CHECKED TAG VERIFIED] %s\n%!" name)source_restored_fitted_key_checked_tag_theorems;;
