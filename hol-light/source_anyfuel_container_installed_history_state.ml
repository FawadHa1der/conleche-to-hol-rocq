(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_history_final_static;;
open Source_anyfuel_container_installed_history_record;;
open Source_anyfuel_prefix;;
open Source_container_history_state;;
open Source_container_history_static_bridge;;
open Source_container_history_stored_fold;;
open Source_container_lfp_state;;
open Source_generated_final_runtime_shape;;
open Source_graph_rec_assignment;;
open Source_rec_value_lookup;;
open Source_resolution_lookup_growth;;

let SOURCE_ANYFUEL_CONTAINER_INSTALLED_HISTORY_STATE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np incoming gens rows recOf envR nested block find history. !hcalls:source_calls. !hpins.
   let rd=source_passReading q in let shape=source_passShape q in
   SetTheory S /\ source_containerHistoryState S cval env /\
   source_anyFuelPrefix history hpins fe /\
   source_verifiedChecks mode /\
   source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\
   source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\
   source_lfpShapeCoverage blocks /\
   source_generationReady g /\
   source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) /\
   source_lfpInjectionCoverage S blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorValueCoverage S cval env blocks /\
   source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_lfpCtorReturnArityCoverage env blocks /\
   source_classesCtors(source_pureKnot mode anyFuel)env shape tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   find=Env_find env /\
   np=source_bs_nP shape /\
   recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\
   source_genParams g=source_passParams q ==>
   source_containerHistoryState S(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find shape 0 rows env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_STATIC_STATE)))SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_STATIC_STATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_STATE](ASSUME `source_containerHistoryState S cval env`)) THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_consBlockRecsT find(source_passShape q)0 rows env)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
      `q:source_block_pass`;`env:kenv`;`nested:bool`;`block:constant_info list`;
      `rows:(constant_val#source_target_major#kexpr list)list`]SOURCE_GENERATED_FINAL_RUNTIME_SHAPE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME `find=Env_find env`)]th))];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_GRAPH_REC_READINGS] THEN MATCH_MP_TAC SOURCE_RECS_RETAINED_READINGS THEN
    MP_TAC(MATCH_MP SOURCE_GEN_REC_FRESH(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!i row. source_nthOption rows i=SOME row ==>
    source_containerGeneratedHistory S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
      (source_consBlockRecsT find(source_passShape q)0 rows env)(cv_name(FST row))` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`i:num`;`row:constant_val#source_target_major#kexpr list`] THEN DISCH_TAC THEN
    MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_INSTALLED_GENERATED_HISTORY_RECORD)))SOURCE_ANYFUEL_CONTAINER_INSTALLED_GENERATED_HISTORY_RECORD) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerRecursorHistoryState S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
     `source_graphRecReadings S cval env blocks g(source_passReading q)rows`;
     `rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;`source_passShape q`;`0`]
     SOURCE_CONTAINER_HISTORY_STORED_RECS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_FROM_STATIC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_container_installed_history_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_INSTALLED_HISTORY_STATE",SOURCE_ANYFUEL_CONTAINER_INSTALLED_HISTORY_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_installed_history_state_theorems;;
