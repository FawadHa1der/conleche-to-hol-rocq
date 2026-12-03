(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Recursor_transfer;;
open Source_anyfuel_container_history_final_model;;
open Source_anyfuel_container_history_graph_state;;
open Source_anyfuel_container_history_services;;
open Source_anyfuel_prefix;;
open Source_container_generated_history;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_generated_callee_selection;;
open Source_resolution_reading;;
open Source_runtime_iota_shape;;

let SOURCE_ANYFUEL_CONTAINER_INSTALLED_GENERATED_HISTORY_RECORD = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np incoming gens rows recOf envR nested block find i row history. !hcalls:source_calls. !hpins.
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
   source_nthOption rows i=SOME row /\
   find=Env_find env /\
   np=source_bs_nP shape /\
   recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\
   source_genParams g=source_passParams q ==>
   source_containerGeneratedHistory S(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find shape 0 rows env)(cv_name(FST row))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`g:source_class_gen`;`source_blockK(source_passShape q)`;`incoming:constant_val list`;`gens:constant_val list`]
      SOURCE_PASS_GENERATED_RECURSOR_COUNT) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(ASSUME `source_containerHistoryState S cval env`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_RUNTIME_IOTA_SHAPE] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_GRAPH_MODEL)))SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_GRAPH_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_containerHistoryState S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)envR` ASSUME_TAC THENL
   [MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_BARE_GRAPH_STATE)))SOURCE_ANYFUEL_CONTAINER_HISTORY_BARE_GRAPH_STATE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->MATCH_ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME
      `envR=source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env`)]th))];ALL_TAC] THEN
  SUBGOAL_THEN `!psi. source_callsSound S cval env psi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!psi. source_callsSound S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)envR psi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_GENERATED_HISTORY;LET_DEF;LET_END_DEF] THEN
  (fun goal->let _,def=strip_forall(concl SOURCE_CONTAINER_GENERATED_HISTORY) in
    let vs,_=strip_exists(rhs def) in MAP_EVERY EXISTS_TAC vs goal) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[GradedTransfer;SOURCE_RETAINED_NAMES]);;
let source_anyfuel_container_installed_history_record_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_INSTALLED_GENERATED_HISTORY_RECORD",SOURCE_ANYFUEL_CONTAINER_INSTALLED_GENERATED_HISTORY_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_installed_history_record_theorems;;
