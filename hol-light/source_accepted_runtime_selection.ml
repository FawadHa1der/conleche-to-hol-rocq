(* Actual accepted metadata selects the precise runtime constructor and
   transfers its persistent laws into the constructed recursor model. *)
open Con_leche;;
open Source_graph_assignment_model;;
open Source_graph_rec_assignment;;
open Source_selected_runtime_layout;;
open Source_generated_runtime_laws;;
open Source_stored_injection_law;;
open Source_rule_scope_install;;
open Source_block_iota_scopes;;
let SOURCE_ACCEPTED_RUNTIME_CTOR_SELECTION = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row c j x actual count fields.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find shape 0 rows env in
   let tag=source_callRecursor rd c in let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) /\
   source_rulesScoped env /\ source_lfpInjectionCoverage S blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorReturnArityCoverage env blocks /\
   source_classesCtors(source_core mode)env shape tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_nthOption rows i=SOME row /\ source_nthOption(source_readClasses rd)i=SOME c /\
   source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
   Env_find out(cv_name(source_ctorVal x))=SOME(CICtor actual count fields) ==>
   GradedEnvModel S out next /\ GradedTransfer S cval env next out /\ source_retainedNames cval env next out /\
   source_rulesScoped out /\
   Env_find out(cv_name(FST row))=SOME(CIRec(FST row)(source_majorIdxAt shape i)(source_rulePrefixAt shape i)
      (source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row)))) /\
   tag<LENGTH(source_readClasses rd) /\ source_callClass rd tag=c /\
   MEM c(source_readClasses rd) /\ FST(SND row)=major /\
   source_rulePrefixAt shape i=LENGTH(source_genPrefix g) /\
   source_majorIdxAt shape i=source_rulePrefixAt shape i+LENGTH(source_lfpIndices D m) /\
   LENGTH(source_lfpIndices D m)=source_majorIdxAt shape i-source_rulePrefixAt shape i /\
   source_majorNumParams major=LENGTH(source_lfpParams D) /\ LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   ?fs former caps rc cvi.
    source_nthOption(source_bs_recs shape)i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
    source_classRecTyOk(source_core mode)env g(source_blockK shape)rc cvi c=INR(FST row) /\
    actual=source_ctorVal x /\ count=LENGTH(source_lfpParams D) /\ fields=source_ctorNumFields x /\
    MEM D blocks /\ m<source_lfpMembers D /\ m<source_lfpWidth D /\ source_lfpInjectionLaw S D /\
    source_lfpFormerRecord S D out next /\ source_lfpFormerEntry D out m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next out /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name(source_ctorVal x)) /\
    Env_find out(cv_name(source_ctorVal x))=SOME(CICtor(source_ctorVal x)(LENGTH(source_lfpParams D))(source_ctorNumFields x)) /\
    source_lfpCtorDomain S D m j(source_ctorVal x)(source_ctorNumFields x) /\ source_lfpCtorRawSyntax(source_ctorVal x) /\
    source_lfpCtorUniform D(source_ctorVal x) /\ source_lfpCtorCanonicalSupport D(source_ctorVal x) /\
    cv_lparams(source_ctorVal x)=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    source_lfpCtorValues S D next out /\ source_lfpCtorParamLaw S D(source_ctorVal x)next out /\
    source_lfpCtorResult D m j(source_ctorVal x)(source_ctorNumFields x) /\
    source_lfpCtorReturnArity D m(source_ctorVal x)(source_ctorNumFields x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_GRAPH_RECS_MODEL)))SOURCE_ACCEPTED_GRAPH_RECS_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;`source_passShape q`,`p:source_block_shape`;
    `source_passReading q`,`rd:source_class_read`;`source_passParams q`,`params:kexpr list`;
    `source_passTable q`,`tbl:source_nest_ctor_nf list`;`source_passClasses q`,`ms:source_target_major list`;
    `source_passFormers q`,`cvs:constant_val list`])
    (fst(strip_forall(concl SOURCE_ACCEPTED_GRAPH_RECS_RETAINED))))SOURCE_ACCEPTED_GRAPH_RECS_RETAINED) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_SELECTED_RUNTIME_LAYOUT)))SOURCE_SELECTED_RUNTIME_LAYOUT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val` STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(SPECL[`source_passReading q`;`c:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;`source_callRecursor(source_passReading q)c`,`k:num`])
    (fst(strip_forall(concl SOURCE_PASS_CALL_CLASS_BOUND))))SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;`source_passReading q`,`rd:source_class_read`;
    `source_callRecursor(source_passReading q)c`,`k:num`;
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`next:kname->(kname->num)->V`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`out:kenv`])
    (fst(strip_forall(concl SOURCE_PASS_RUNTIME_CTOR_LAWS))))SOURCE_PASS_RUNTIME_CTOR_LAWS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_rulesScoped(source_consBlockRecsT find(source_passShape q)0 rows env)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_RULES_SCOPE THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`env:kenv`;`nested:bool`;`source_passParams q`;`source_passTable q`;`source_passReading q`;
      `source_passClasses q`;`source_passFormers q`;`block:constant_info list`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_PASS_CLASS_SCOPE THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;`source_passTable q`;
      `source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
    `source_passShape q`;`0`;`env:kenv`;`i:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`former:constant_val`;`caps:ind_caps`;`rc:source_rec_shape`;`cvi:constant_val`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_INJECTION_COVERAGE]);;
let source_accepted_runtime_selection_theorems=["SOURCE_ACCEPTED_RUNTIME_CTOR_SELECTION",SOURCE_ACCEPTED_RUNTIME_CTOR_SELECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RUNTIME SELECTION VERIFIED] %s\n%!" name)source_accepted_runtime_selection_theorems;;
