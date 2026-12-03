(* Full actual stored recursor reduction, including the structural frame
   and annotated-leaf clauses of the service contract. The actual final
   declaration history supplies runtime scope and preparation invariants. *)
open Con_leche;;
open Source_executed_stored_iota;;
open Source_accepted_iota_shape;;
open Source_graph_assignment_model;;
open Source_rec_eta_build;;
open Source_claims;;
open Source_context;;
open Source_iota_fit;;
let SOURCE_EXECUTED_STORED_IOTA_RED = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row phi us calls d e result coreMode limit fuel history hcalls hpins runtimeHistory runtimeCalls runtimePins runtimeFe.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find shape 0 rows env in
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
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
   source_nthOption rows i=SOME row /\
   getAppFn e=EConst(cv_name(FST row))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   source_etaBuildValues S cval env /\ find=Env_find env /\
   (!n. n<=limit ==> source_callsSound S next out phi(source_pureKnot coreMode n)) /\
   fuel<=limit /\ calls=source_pureKnot coreMode fuel /\
   np=source_bs_nP shape /\ recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\ source_genParams g=source_passParams q /\
   source_checkFullFold runtimeCalls runtimePins source_fullEmpty runtimeHistory=INR runtimeFe /\ out=source_flattenEnv runtimeFe ==>
   source_redClaim S next out phi d e result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `calls=source_pureKnot coreMode fuel`]) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_GRAPH_RECS_MODEL)))SOURCE_ACCEPTED_GRAPH_RECS_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading q`;`source_core mode`;`source_passShape q`;`nested:bool`;
    `source_passParams q`;`source_passTable q`;`source_passClasses q`;`source_passFormers q`;
    `block:constant_info list`;`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`]
    SOURCE_ACCEPTED_GRAPH_RECS_ETA_BUILD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`cval:kname->(kname->num)->V`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`env:kenv`;
    `runtimeHistory:kdeclaration list`,`ds:kdeclaration list`;`runtimeCalls:source_calls`,`hcalls:source_calls`;
    `runtimePins:nat_pin_set list`,`pins:nat_pin_set list`;`runtimeFe:source_full_env`,`fe:source_full_env`;
    `result:kexpr`,`out:kexpr`])
    (fst(strip_forall(concl SOURCE_ACCEPTED_IOTA_SHAPE))))SOURCE_ACCEPTED_IOTA_SHAPE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`Gamma:kexpr list`;`rho:num->V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(Gamma:kexpr list)=d` ASSUME_TAC THENL
   [UNDISCH_TAC `source_ctxOkS S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
     (source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma e` THEN
    REWRITE_TAC[SOURCE_CTXOKS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
     (source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho e` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_IOTA_GOOD] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_pureKnot coreMode fuel`,`calls:source_calls`])
    (fst(strip_forall(concl SOURCE_EXECUTED_STORED_IOTA_EQUAL))))SOURCE_EXECUTED_STORED_IOTA_EQUAL) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]);;
let source_stored_iota_red_claim_theorems=["SOURCE_EXECUTED_STORED_IOTA_RED",SOURCE_EXECUTED_STORED_IOTA_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED IOTA RED CLAIM VERIFIED] %s\n%!" name)source_stored_iota_red_claim_theorems;;
