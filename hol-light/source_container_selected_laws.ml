(* Executed constructor generation selects all stored semantic companions
   at the exact generated constructor position, before runtime decoding. *)
open Con_leche;;
open Source_block_shape;;
open Source_canonical_context;;
open Source_generated_stored_maps;;
open Source_container_selected_record;;

open Source_generated_selected_record;;
open Source_selected_ctor_laws;;
open Source_class_ctor_order;;
let SOURCE_PASS_CONTAINER_GENERATED_CTOR_LAWS = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j x np.
   let cv=source_ctorVal x in let nf=source_ctorNumFields x in
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nthOption(source_getDefault(source_genCtors g)(source_callClass rd k)[])j=SOME x /\
   source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorReturnArityCoverage env blocks ==>
   ?fs former caps.
    MEM D blocks /\ m<source_lfpMembers D /\
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    source_lfpCtorValues S D cval env /\ source_lfpCtorParamLaw S D cv cval env /\
    source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnArity D m cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_majorCtors(source_storedClassMajor g rd k))j=
    SOME(source_ctorVal x,source_ctorNumFields x)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`rd:source_class_read`;
      `source_genClasses g`;`source_genCtors g`;`source_callClass rd k`]SOURCE_GENERATED_CTORS_METADATA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th->REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;GSYM th]) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_ctorVal x`,`cv:constant_val`;`source_ctorNumFields x`,`nf:num`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_SELECTED_CTOR_RECORD))))SOURCE_PASS_CONTAINER_SELECTED_CTOR_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g rd k`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `blocks:source_lfp_datum list`;`source_storedClassMember blocks g rd k`;`j:num`;`fs:kexpr list`;
    `source_ctorVal x`;`source_ctorNumFields x`]SOURCE_SELECTED_CTOR_LAWS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`former:constant_val`;`caps:ind_caps`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_selected_laws_theorems=["SOURCE_PASS_CONTAINER_GENERATED_CTOR_LAWS",SOURCE_PASS_CONTAINER_GENERATED_CTOR_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER SELECTED LAWS VERIFIED] %s\n%!" name)source_container_selected_laws_theorems;;
