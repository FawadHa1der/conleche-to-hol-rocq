open Con_leche;;
open Source_generated_stored_maps;;
open Source_stored_named_record;;
open Source_generated_call_callee;;
open Source_stored_lfp_state;;
open Source_stored_lfp_parameters;;
let SOURCE_CONTAINER_CLASS_CALL_RECORD = prove
 (`!S cval env blocks g rd t cv caps.
   let major=source_getDefault(source_genClasses g)t source_defaultMajor in
   let tag=source_callRecursor rd t in
   let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in
   source_lfpStoredRecords S env cval blocks /\ MEM t(source_readClasses rd) /\
   (?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=SOME(source_majorInd major)) /\
   Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) ==>
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   m<source_lfpWidth D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D /\
   source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL[`rd:source_class_read`;`t:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MEMBER;SOURCE_STORED_CLASS_MAJOR] THEN
  MATCH_MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_STORED_NAMED_DATUM_SUPPORTED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CONTAINER_CLASS_CALL_PARAM_SAT = prove
 (`!S cval env phi rho prefix blocks g rd t cv caps.
   let major=source_getDefault(source_genClasses g)t source_defaultMajor in
   let tag=source_callRecursor rd t in
   let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in
   let values=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
    (source_majorArgs major) in
   source_lfpStoredRecords S env cval blocks /\ MEM t(source_readClasses rd) /\
   (?A i. MEM A blocks /\ source_nthOption(source_lfpNames A)i=SOME(source_majorInd major)) /\
   Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels major))(\i. st_empty S)(source_lfpOwnParams D m)values ==>
   source_lfpParamSat S D(source_storedClassLevels blocks g rd phi tag)
    (source_storedClassParams S cval env phi rho prefix g rd tag)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`t:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`rd:source_class_read`;`t:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR] THEN
  MATCH_MP_TAC SOURCE_LFP_MEMBER_PARAMETER_SAT THEN
  MAP_EVERY EXISTS_TAC[`source_storedClassMember blocks g rd(source_callRecursor rd t)`;
    `source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let source_container_call_records_theorems=[
 "SOURCE_CONTAINER_CLASS_CALL_RECORD",SOURCE_CONTAINER_CLASS_CALL_RECORD;
 "SOURCE_CONTAINER_CLASS_CALL_PARAM_SAT",SOURCE_CONTAINER_CLASS_CALL_PARAM_SAT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED STORED MAPS VERIFIED] %s\n%!" name)source_container_call_records_theorems;;
