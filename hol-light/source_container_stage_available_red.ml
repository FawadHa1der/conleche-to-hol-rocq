(* Actual runtime composition under concrete stage metadata. These guards
   can be preserved in internal checker stores without inventing a completed
   declaration history for a temporary environment. *)
open Con_leche;;
open Source_prepare_available_construction;;

open Source_container_stage_available_execution;;
open Source_state_available_iota_shape;;
open Graded_kernel;;
open Source_claims;;
open Source_context;;
open Source_iota_fit;;

let SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_RED = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row phi us calls d e result coreMode limit fuel history hcalls hpins runtimeVal runtimeEnv.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=runtimeVal in
   let out=runtimeEnv in
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
   SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\ source_lfpPositiveIndexCoverage blocks /\
   (!psi. source_callsSound S cval env psi(source_core mode)) /\
   (!psi. source_callsSound S(source_graphRecReadings S cval env blocks g rd rows)envR psi(source_core mode)) /\
   GradedEnvModel S out next /\ GradedTransfer S cval env next out /\
   GradedTransfer S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)next out /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)runtimeVal runtimeEnv /\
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
   source_etaAvailableValues S next out /\ find=Env_find env /\
   (!n. n<=limit ==> source_callsSound S next out phi(source_pureKnot coreMode n)) /\
   fuel<=limit /\ calls=source_pureKnot coreMode fuel /\
   np=source_bs_nP shape /\ recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\ source_genParams g=source_passParams q /\
   source_runtimeIotaShape runtimeEnv ==>
   source_redClaim S next out phi d e result`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `calls=source_pureKnot coreMode fuel`]) THEN
  REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[
    `runtimeVal:kname->(kname->num)->V`,`cval:kname->(kname->num)->V`;
    `runtimeEnv:kenv`,`env:kenv`;
    `result:kexpr`,`out:kexpr`])
    (fst(strip_forall(concl SOURCE_STATE_AVAILABLE_IOTA_SHAPE))))SOURCE_STATE_AVAILABLE_IOTA_SHAPE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`Gamma:kexpr list`;`rho:num->V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(Gamma:kexpr list)=d` ASSUME_TAC THENL
   [UNDISCH_TAC `source_ctxOkS S(runtimeVal)
     (runtimeEnv)phi d Gamma e` THEN
    REWRITE_TAC[SOURCE_CTXOKS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S(runtimeVal)
     (runtimeEnv)phi d Gamma rho e` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_IOTA_GOOD] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_pureKnot coreMode fuel`,`calls:source_calls`])
    (fst(strip_forall(concl SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_EQUAL))))SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_EQUAL) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]);;
let source_container_stage_available_red_theorems=["SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_RED",SOURCE_CONTAINER_STAGE_AVAILABLE_IOTA_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STAGE AVAILABLE RED VERIFIED] %s\n%!" name)source_container_stage_available_red_theorems;;
