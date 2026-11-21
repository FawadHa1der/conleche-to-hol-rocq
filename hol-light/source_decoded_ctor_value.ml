(* A decoded member of the actual fitted graph domain supplies all field
   and common-parameter fits needed by the persistent constructor law. *)
open Con_leche;;
open Source_stored_ctor_value_application;;
open Source_fitted_decoded_fields;;
open Source_stored_parameter_frame_fit;;
open Source_stored_lfp_former;;
let SOURCE_FITTED_DECODED_CTOR_VALUE = prove
 (`!S count data levels params member u c j xs env cval phi rho us values n former caps cv np nf.
   SetTheory S /\ st_mem S u(source_fittedClassUnion S count data levels params member) /\
   source_classDecoded S count data levels params member u(c,(j,xs)) /\
   source_lfpFormerRecord S(data c)env cval /\
   source_lfpFormerEntry(data c)env(member c)n former caps /\
   source_nthOption(source_lfpNames(data c))(member c)=SOME n /\
   member c<source_lfpMembers(data c) /\ LENGTH(values:V list)=LENGTH(source_lfpParams(data c)) /\
   params c=source_consValues values(\i. st_empty S) /\ levels c=Level_substFn phi(cv_lparams cv)us /\
   source_lfpCtorValues S(data c)cval env /\ source_nthOption(source_lfpCtorNames(data c)(member c))j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv np nf) ==>
   spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)(APPEND values xs)=
    source_lfpInjection(data c)(levels c)(member c)j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`params:num->num->V`;
    `member:num->num`;`u:V`;`c:num`;`j:num`;`xs:V list`]SOURCE_FITTED_DECODED_PARAMETERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`params:num->num->V`;
    `member:num->num`;`u:V`;`c:num`;`j:num`;`xs:V list`]SOURCE_DECODED_STORED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues((data:num->source_lfp_datum)c))(source_lfpFrozenEnv(data c))
    ((levels:num->kname->num)c)(\i. st_empty S)(source_lfpParams(data c))values` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_PARAMETER_FRAME_FIT THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`(member:num->num)c`;`n:kname`;`former:constant_val`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_CTOR_VALUE_APPLICATION THEN
  MAP_EVERY EXISTS_TAC[`np:num`;`nf:num`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_decoded_ctor_value_theorems=["SOURCE_FITTED_DECODED_CTOR_VALUE",SOURCE_FITTED_DECODED_CTOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECODED CTOR VALUE VERIFIED] %s\n%!" name)source_decoded_ctor_value_theorems;;
