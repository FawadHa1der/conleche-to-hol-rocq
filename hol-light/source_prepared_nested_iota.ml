(* Actual major preparation discharges the reduction premise of the
   selected nested-rule graph theorem, for K, eta and And branches. *)
open Con_leche;;
open Source_claims;;
open Source_eta_build_family;;
open Source_rec_eta_build;;
open Source_resolution_eta_store;;
open Source_resolution_lookup_growth;;
open Source_selected_nested_iota;;
open Source_graph_assignment_model;;
open Source_prepare_construction_sound;;
let SOURCE_PREPARED_NESTED_IOTA_EQUAL = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row c j x actual count fields phi rho us calls d e result Gamma prepared rl usj coreMode limit fuel.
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
   Env_find out(cv_name(source_ctorVal x))=SOME(CICtor actual count fields) /\
   getAppFn e=EConst(cv_name(FST row))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) /\
   source_etaBuildValues S cval env /\ find=Env_find env /\
   (!n. n<=limit ==> source_callsSound S next out phi(source_pureKnot coreMode n)) /\
   fuel<=limit /\ calls=source_pureKnot coreMode fuel /\
   LENGTH Gamma=d /\ GSat S next out Gamma phi rho /\
   source_iotaGood S next out phi d Gamma rho e /\
   getAppFn prepared=EConst(cv_name(source_ctorVal x))usj /\
   MEM rl(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row))) /\
   rr_ctorParams rl=source_majorNumParams major /\ rr_nfields rl=source_ctorNumFields x /\
   LENGTH(getAppArgs prepared)=rr_ctorParams rl+rr_nfields rl /\ source_majorMember major=NONE /\
   source_iotaCase3 out rl actual(FST(source_recFireComparands rl(cv_lparams(FST row))us(cv_lparams actual)(getAppArgs e)(source_rulePrefixAt shape i))) /\
   np=source_bs_nP shape /\ recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\ source_genParams g=source_passParams q /\
   source_prepareMajor mode calls out d(cv_name(FST row))
    (source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row)))
    (source_nth(source_majorIdxAt shape i)(getAppArgs e))=INR prepared /\
   source_findRecRule(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row)))
    (cv_name(source_ctorVal x))=SOME rl /\
   source_classGenRule g recOf(MAP LParam(source_recCommonLps shape))c x=SOME(rr_rhs rl) /\
   source_callCtor g rd tag j=x /\
   source_fireCheck mode calls out d(FST row)(source_majorIdxAt shape i)(source_rulePrefixAt shape i)rl actual us usj
    (getAppArgs e)(getAppArgs prepared)=INR T ==>
   GradedDenoted S next out(source_readAt d result)phi rho /\
   interp S next out(source_readAt d result)phi rho=interp S next out(source_readAt d e)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `calls=source_pureKnot coreMode fuel`]) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_GRAPH_RECS_MODEL)))SOURCE_ACCEPTED_GRAPH_RECS_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_callsSound S
    (source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env) phi(source_pureKnot coreMode fuel)` ASSUME_TAC THENL
   [ACCEPT_TAC(MATCH_MP(SPEC `fuel:num`(ASSUME
     `!n. n<=limit ==> source_callsSound S
       (source_graphRecReadings S cval env blocks g(source_passReading q)rows)
       (source_consBlockRecsT find(source_passShape q)0 rows env)phi(source_pureKnot coreMode n)`))
      (ASSUME `fuel<=limit`));ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading q`;`source_core mode`;`source_passShape q`;`nested:bool`;
    `source_passParams q`;`source_passTable q`;`source_passClasses q`;`source_passFormers q`;
    `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`]
    SOURCE_ACCEPTED_GRAPH_RECS_ETA_BUILD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
    `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;
    `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;`0`]
    SOURCE_GEN_REC_LOOKUP_GROWTH) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`source_consBlockRecsT find(source_passShape q)0 rows env`;
    `FST(row:constant_val#source_target_major#kexpr list)`;`source_rulePrefixAt(source_passShape q)i`;
    `FST(SND(row:constant_val#source_target_major#kexpr list))`;`SND(SND(row:constant_val#source_target_major#kexpr list))`]
    SOURCE_TGT_RULES_ETA_GROW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th->ASSUME_TAC(REWRITE_RULE[GSYM(ASSUME `find=Env_find env`)]th))] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`cval:kname->(kname->num)->V`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`env:kenv`;
    `cv_name(FST(row:constant_val#source_target_major#kexpr list))`,`recName:kname`;
    `source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))(source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))(SND(SND(row:constant_val#source_target_major#kexpr list)))`,`rules:rec_rule list`;
    `source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)`,`major:kexpr`;
    `prepared:kexpr`,`out:kexpr`])
    (fst(strip_forall(concl SOURCE_PREPARE_CONSTRUCTION_SOUND))))SOURCE_PREPARE_CONSTRUCTION_SOUND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_pureKnot coreMode fuel`,`calls:source_calls`])
    (fst(strip_forall(concl SOURCE_SELECTED_NESTED_IOTA_EQUAL))))SOURCE_SELECTED_NESTED_IOTA_EQUAL) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_prepared_nested_iota_theorems=[
 "SOURCE_PREPARED_NESTED_IOTA_EQUAL",SOURCE_PREPARED_NESTED_IOTA_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREPARED NESTED IOTA VERIFIED] %s\n%!" name)source_prepared_nested_iota_theorems;;
