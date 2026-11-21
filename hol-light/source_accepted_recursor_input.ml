(* A complete fitting generated recursor input enters the actual tagged
   graph domain; its declared result is exactly the graph's motive bound. *)
open Con_leche;;
open Source_selected_callee_metadata;;
open Source_recursor_fitted_domain;;
open Source_fitted_class_union;;
open Source_positive_generated_bound;;
open Source_stored_positive_indices;;
let SOURCE_ACCEPTED_RECURSOR_GRAPH_INPUT = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g c np phi rho slot fvs major ty values.
   let rd=source_passReading q in let tag=source_callRecursor rd c in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho in
   let member=source_storedClassMember blocks g rd in
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   MEM c(source_readClasses rd) /\ source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    st_mem S(c_unionTagged(st_core S)tag(source_classPoint S data levels member tag indices)v)
      (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels(params prefix g rd)member) /\
    interp S cval env(source_recursorResult g c fvs major)phi(source_consValues values rho)=
     source_generatedBound S data member g rd prefix
      (c_unionTagged(st_core S)tag(source_classPoint S data levels member tag indices)v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`])
    (fst(strip_forall(concl SOURCE_SELECTED_CALLEE_METADATA))))SOURCE_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_passReading q`;`c:num`]SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading q`;`c:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_CLASS_CALL_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`D:source_lfp_datum`;
    `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`m:num`])
    (fst(strip_forall(concl SOURCE_FITTING_RECURSOR_STORED_FITS))))SOURCE_FITTING_RECURSOR_STORED_FITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_storedClassLevels blocks g(source_passReading q)phi(source_callRecursor(source_passReading q)c)=
    Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
    source_storedClassParams S cval env phi rho prefix g(source_passReading q)(source_callRecursor(source_passReading q)c)=
    source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  (fun goal -> let th=ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` in
    let lps=ASSUME `cv_lparams cv=source_lfpLparams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))` in
    (RULE_ASSUM_TAC(REWRITE_RULE[th;lps]) THEN ASSUME_TAC th THEN ASSUME_TAC lps)goal) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FITTED_CLASS_UNION_MEMBER THEN ASM_REWRITE_TAC[SOURCE_CLASS_CARRIER;SOURCE_CLASS_POINT];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_lfpIndexLevel(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))
    (source_storedClassLevels blocks g(source_passReading q)phi(source_callRecursor(source_passReading q)c))
    (source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))=0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_CLASS_POSITIVE_INDEX THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)`;
    `source_storedClassLevels blocks g(source_passReading q)phi`;`source_storedClassMember blocks g(source_passReading q)`;
    `g:source_class_gen`;`source_passReading q`;`prefix:V list`;`source_callRecursor(source_passReading q)c`;
    `indices:V list`;`v:V`]SOURCE_GENERATED_BOUND_POSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_passReading q`;`source_callRecursor(source_passReading q)c`;`slot:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_GENERATED_MOTIVE_VALUE_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GENERATION_READY];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[SPINE_APPS_APPEND;spine_apps]]);;
let source_accepted_recursor_input_theorems=["SOURCE_ACCEPTED_RECURSOR_GRAPH_INPUT",SOURCE_ACCEPTED_RECURSOR_GRAPH_INPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSOR INPUT VERIFIED] %s\n%!" name)source_accepted_recursor_input_theorems;;
