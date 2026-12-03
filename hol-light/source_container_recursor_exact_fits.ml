(* The actual accepted class and selected persistent record supply exact
   fixed-base common parameter and index fits for the complete caller. *)
open Con_leche;;
open Source_container_callee_metadata;;
open Source_recursor_exact_fits;;
open Source_generated_call_callee;;
open Source_container_call_records;;
open Source_container_executed_call_member;;
open Source_container_lfp_state;;
open Source_stored_lfp_state;;
open Source_generated_stored_maps;;
let SOURCE_CONTAINER_RECURSOR_EXACT_FITS = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g c np phi rho slot fvs major ty values.
   let rd=source_passReading q in let tag=source_callRecursor rd c in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho in
   let member=source_storedClassMember blocks g rd in
   let D=data tag in let m=member tag in
   SetTheory S /\ EnvModel_pred S env cval /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   MEM c(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)
      (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(levels tag)
      (\i. st_empty S)(source_lfpParams D)
      (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
        (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
    source_lfpParamSat S D(levels tag)(params prefix g rd tag) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(levels tag)
      (params prefix g rd tag)(source_lfpIndices D m)indices /\
    st_mem S v(st_app S(source_lfpCarrier S D(levels tag)(params prefix g rd tag)m)
      (source_tupW S(source_lfpIndexLevel D(levels tag)m)indices))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`])
    (fst(strip_forall(concl SOURCE_CONTAINER_SELECTED_CALLEE_METADATA))))SOURCE_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_passReading q`;`c:num`]SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`;`source_core mode`,`r:source_calls`])
    (fst(strip_forall(concl SOURCE_CONTAINER_EXECUTED_CALL_MEMBER))))SOURCE_CONTAINER_EXECUTED_CALL_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading q`;`c:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`D:source_lfp_datum`;
    `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`m:num`])
    (fst(strip_forall(concl SOURCE_FITTING_RECURSOR_EXACT_FITS))))SOURCE_FITTING_RECURSOR_EXACT_FITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN
  ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]);;
let source_container_recursor_exact_fits_theorems=["SOURCE_CONTAINER_RECURSOR_EXACT_FITS",SOURCE_CONTAINER_RECURSOR_EXACT_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSOR EXACT FITS VERIFIED] %s\n%!" name)source_container_recursor_exact_fits_theorems;;
