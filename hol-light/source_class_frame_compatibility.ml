(* Compatibility relates a source occurrence to every generated class
   with its actual datum, member, universe valuation and parameter vector.
   Lower bases may differ and repeated class rows remain distinct tags. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_generated_call_callee;;
open Source_stored_fitted_base_transport;;
let SOURCE_LFP_SAME_PARAMETERS = new_definition
 `source_lfpSameParameters D first second <=> ?values base base'.
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   first=source_consValues values base /\ second=source_consValues values base'`;;
let SOURCE_CLASS_COMPATIBLE = new_definition
 `source_classCompatible count data levels params member D phi frame m c <=>
   c<count /\ data c=D /\ member c=m /\ levels c=phi /\ source_lfpSameParameters D(params c)frame`;;
let SOURCE_LFP_SAME_PARAMETERS_SYM = prove
 (`!D first second. source_lfpSameParameters D first second ==> source_lfpSameParameters D second first`,
  REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN MESON_TAC[]);;
let SOURCE_LFP_SAME_PARAMETERS_TRANSPORT = prove
 (`!S D env cval m n cv caps phi first second. SetTheory S /\
   source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpSameParameters D first second /\ source_lfpParamSat S D phi first ==>
   source_lfpParamSat S D phi second /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi first second(source_lfpIndices D m) /\
   source_lfpIndexSpace S D phi first m=source_lfpIndexSpace S D phi second m /\
   source_lfpCarrier S D phi first m=source_lfpCarrier S D phi second m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpSameParameters D first second` THEN REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `values:V list`(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `base':num->V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
   `cv:constant_val`;`caps:ind_caps`;`values:V list`;`phi:kname->num`;`base:num->V`;`base':num->V`]
   SOURCE_LFP_FITTED_BASE_TRANSPORT) THEN
  REWRITE_TAC[GSYM(ASSUME `first=source_consValues values base`);GSYM(ASSUME `second=source_consValues values base'`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let SOURCE_STORED_CLASS_MATCH_COMPATIBLE = prove
 (`!S cval env phi rho prefix blocks g rd t D m psi values base frame.
   MEM t(source_readClasses rd) /\
   D=source_storedDatum blocks(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor)) /\
   m=source_lfpMember D(source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor)) /\
   psi=Level_substFn phi(source_lfpLparams D)(source_majorLevels(source_getDefault(source_genClasses g)t source_defaultMajor)) /\
   values=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
    (source_majorArgs(source_getDefault(source_genClasses g)t source_defaultMajor)) /\
   LENGTH(values:V list)=LENGTH(source_lfpParams D) /\ frame=source_consValues values base ==>
   source_classCompatible(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)D psi frame m(source_callRecursor rd t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rd:source_class_read`;`t:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MAJOR];
    ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MEMBER;SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MAJOR];
    ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MAJOR];
    REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN
    MAP_EVERY EXISTS_TAC[`values:V list`;`\i:num. st_empty S`;`base:num->V`] THEN
    REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     ASM_REWRITE_TAC[SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR];FIRST_ASSUM ACCEPT_TAC]]);;
let source_class_frame_compatibility_theorems=[
 "SOURCE_LFP_SAME_PARAMETERS_SYM",SOURCE_LFP_SAME_PARAMETERS_SYM;
 "SOURCE_LFP_SAME_PARAMETERS_TRANSPORT",SOURCE_LFP_SAME_PARAMETERS_TRANSPORT;
 "SOURCE_STORED_CLASS_MATCH_COMPATIBLE",SOURCE_STORED_CLASS_MATCH_COMPATIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS FRAME COMPATIBILITY VERIFIED] %s\n%!" name)source_class_frame_compatibility_theorems;;
