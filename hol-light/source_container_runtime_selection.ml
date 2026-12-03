(* Historical selected constructors retain their concrete domain, field,
   parameter and injection laws in a later model. Current graded transfer
   and scoped rules are structural environment invariants. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_generated_call_callee;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_rec_names_accepted;;
open Source_rec_value_lookup;;
open Source_stored_lfp_state;;

open Graded_kernel;;
open Source_ctor_retained_names;;
open Source_resolution_reading;;
open Source_graph_rec_assignment;;
open Source_container_runtime_layout;;
open Source_container_runtime_laws;;
open Source_stored_injection_law;;
open Source_rule_scope_install;;
open Source_block_iota_scopes;;

let SOURCE_CONTAINER_RETAINED_RUNTIME_CTOR_SELECTION = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row c j x actual count fields runtimeVal runtimeEnv.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=runtimeVal in
   let out=runtimeEnv in
   let tag=source_callRecursor rd c in let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   SetTheory S /\ GradedEnvModel S out next /\ GradedTransfer S cval env next out /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)runtimeVal runtimeEnv /\
   source_rulesScoped out /\ source_verifiedChecks mode /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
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
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;`source_passShape q`,`p:source_block_shape`;
    `source_passReading q`,`rd:source_class_read`;`source_passParams q`,`params:kexpr list`;
    `source_passTable q`,`tbl:source_nest_ctor_nf list`;`source_passClasses q`,`ms:source_target_major list`;
    `source_passFormers q`,`cvs:constant_val list`])
    (fst(strip_forall(concl SOURCE_ACCEPTED_GRAPH_RECS_RETAINED))))SOURCE_ACCEPTED_GRAPH_RECS_RETAINED) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval env runtimeVal runtimeEnv` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`source_graphRecReadings S cval env blocks g(source_passReading q)rows`;
      `source_consBlockRecsT find(source_passShape q)0 rows env`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_SELECTED_RUNTIME_LAYOUT)))SOURCE_CONTAINER_SELECTED_RUNTIME_LAYOUT) THEN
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
    `runtimeVal:kname->(kname->num)->V`,`next:kname->(kname->num)->V`;
    `runtimeEnv:kenv`,`out:kenv`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_RUNTIME_CTOR_LAWS))))SOURCE_PASS_CONTAINER_RUNTIME_CTOR_LAWS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;`source_passTable q`;
      `source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
    `source_passShape q`;`0`;`env:kenv`;`i:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `Env_find runtimeEnv(cv_name(FST(row:constant_val#source_target_major#kexpr list)))=
    SOME(CIRec(FST row)(source_majorIdxAt(source_passShape q)i)(source_rulePrefixAt(source_passShape q)i)
      (source_tgtStoredRules find(FST row)(source_rulePrefixAt(source_passShape q)i)(FST(SND row))(SND(SND row))))` ASSUME_TAC THENL
   [(let lookup=ASSUME `Env_find(source_consBlockRecsT find(source_passShape q)0 rows env)
      (cv_name(FST(row:constant_val#source_target_major#kexpr list)))=
      SOME(CIRec(FST row)(source_majorIdxAt(source_passShape q)i)(source_rulePrefixAt(source_passShape q)i)
        (source_tgtStoredRules find(FST row)(source_rulePrefixAt(source_passShape q)i)(FST(SND row))(SND(SND row))))` in
    let retained=SPEC `cv_name(FST(row:constant_val#source_target_major#kexpr list))`
      (REWRITE_RULE[SOURCE_RETAINED_NAMES](ASSUME
        `source_retainedNames(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
          (source_consBlockRecsT find(source_passShape q)0 rows env)runtimeVal runtimeEnv`)) in
    ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_RESOLVED;lookup;distinctness "option"]retained)));ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpWidth(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))=
    source_lfpMembers(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))` ASSUME_TAC THENL
   [ACCEPT_TAC(List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_LFP_FORMER_RECORD](ASSUME
     `source_lfpFormerRecord S(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))runtimeEnv runtimeVal`)))5);ALL_TAC] THEN
  SUBGOAL_THEN `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)<
    source_lfpWidth(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpWidth(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))=
      source_lfpMembers(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpInjectionLaw S(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC `source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`
     (REWRITE_RULE[SOURCE_LFP_INJECTION_COVERAGE](ASSUME `source_lfpInjectionCoverage S blocks`))) THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`former:constant_val`;`caps:ind_caps`;`rc:source_rec_shape`;`cvi:constant_val`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_runtime_selection_theorems=["SOURCE_CONTAINER_RETAINED_RUNTIME_CTOR_SELECTION",SOURCE_CONTAINER_RETAINED_RUNTIME_CTOR_SELECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED RUNTIME SELECTION VERIFIED] %s\n%!" name)source_container_runtime_selection_theorems;;
