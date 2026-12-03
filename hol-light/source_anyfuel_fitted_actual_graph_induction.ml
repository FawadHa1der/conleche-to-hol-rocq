(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_actual_ambient_induction;;
open Source_anyfuel_fitted_actual_class_cover;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_fitted_actual_tag_carrier;;
open Source_anyfuel_prefix;;
open Source_class_pinned_transport;;

let source_anyfuel_actual_graph_induction_trace label goal =
 Printf.printf "[ACTUAL GRAPH INDUCTION STEP] %s\n%!" label; ALL_TAC goal;;

let source_anyfuel_actual_graph_induction_accept label goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL GRAPH INDUCTION RESIDUAL] %s: %s\n%s\n%!" label msg(string_of_term(snd goal));failwith msg;;

let source_anyfuel_actual_graph_induction_exact label th goal =
 try ACCEPT_TAC th goal with Failure msg ->
  Printf.printf "[ACTUAL GRAPH INDUCTION EXACT RESIDUAL] %s: %s\nGOAL %s\nTHEOREM %s\n%!"
   label msg(string_of_term(snd goal))(string_of_term(concl th));failwith msg;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_GRAPH_INDUCTION = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules.
   source_retainedNames cval normalEnv next genEnv /\
   normalEnv=source_flattenEnv(source_passEnv pass) /\
   rd=source_passReading pass /\
   source_anyFuelPrefix declarations pins fe /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_natCertified S native normalEnv /\
   source_wfCertified S native normalEnv /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_passTable pass)(source_passClasses pass)=INR (source_genClasses g) /\
   SetTheory S /\
   source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\
   source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
   (!t. LENGTH(source_majorOpeners(source_getDefault (source_genClasses g) t source_defaultMajor))<=
    source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass)) /\
   ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
   source_memberNames(source_passShape pass)=source_ctxNames ctx /\
   source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval normalEnv /\
   source_nameNodup(source_lfpLparams current) /\
   source_lfpNames current=source_ctxNames ctx /\
   source_lfpLparams current=source_ctxLps ctx /\
   LENGTH(source_lfpParams current)=LENGTH(source_ctxParams ctx) /\
   rootPhi=Level_substFn phi(source_lfpLparams current)(MAP LParam(source_lfpLparams current)) /\
   source_lfpParamSat S current rootPhi initial /\
   source_ctxNames ctx=source_memberNames (source_passShape pass) /\
   LENGTH(source_ctxNames ctx)=LENGTH(holes:kexpr list) /\
   source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   GradedEnvModel S(source_flattenEnv fe)priorval /\
   (!psi. source_callsSound S priorval(source_flattenEnv fe)psi(source_pureKnot mode anyFuel)) /\
   source_blockLevelParams inputShape /\
   source_nameNodup(source_memberNames inputShape) /\
   source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes) /\
   cval=source_recordedFormerReadings S priorval(source_flattenEnv fe)ctx iws
    (source_passShape pass)outs(source_passFormers pass) /\
   current=source_recordedLfpData S priorval(source_flattenEnv fe)ctx iws(source_passShape pass)outs /\
   ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape pass)+source_blockK(source_passShape pass))(source_passTable pass) /\
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers pass) /\
   source_lfpLparams current=source_blockLps (source_passShape pass) /\
   LENGTH(source_lfpParams current)=source_bs_nP (source_passShape pass) /\
   rootPhi=Level_substFn phi(source_blockLps (source_passShape pass))(MAP LParam(source_blockLps (source_passShape pass))) /\
   initial=source_consValues(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx))initialBase /\
   source_lfpFormerRecords S (source_flattenEnv fe) priorval blocks /\
   ALL(\name. Env_find (source_flattenEnv fe) name=NONE)(source_ctxNames ctx) /\
   GradedTransfer S cval normalEnv next genEnv /\
   GradedEnvModel S genEnv next /\
   source_callsSound S next genEnv phi(source_pureKnot mode anyFuel) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   ALL(source_resolved normalEnv)(source_ctxNames ctx) /\
   ALL(source_constsResolve normalEnv)(source_ctxParams ctx) /\
   source_posForestSupport normalEnv ctx forest /\
   source_bs_nP (source_passShape pass)=LENGTH (source_ctxParams ctx) /\
   source_checkBlockClasses(source_pureKnot mode anyFuel)normalEnv (source_passShape pass) (source_ctxParams ctx) (source_passCtors pass)=INR(rd,(source_passClasses pass)) /\
   LENGTH(source_genPrefix g)=LENGTH (source_ctxParams ctx)+delta /\
   GSat S cval normalEnv(source_variableContext (source_ctxParams ctx))phi(source_dropFrame delta(source_consValues prefix baseRho)) /\
   GradedEnvModel S normalEnv cval /\
   source_envScoped normalEnv /\
   (!k. source_callsSound S cval normalEnv phi(source_pureKnot mode k)) /\
   source_lfpFormerRecords S normalEnv cval(APPEND blocks[current]) /\
   source_lfpStoredRecords S normalEnv cval blocks /\
   source_posExpansionScope normalEnv blocks(source_ctxNames ctx) /\
   source_lfpCtorReturnGuardCoverage normalEnv blocks /\
   source_lfpConstructorCoverage S normalEnv blocks /\
   source_lfpShapeCoverage blocks /\
   source_lfpNameCoverage normalEnv cval blocks /\
   source_lfpCtorSyntaxCoverage normalEnv blocks /\
   source_lfpCtorResultCoverage normalEnv blocks /\
   source_ctxFind ctx=Env_find normalEnv /\
   LENGTH base=source_hiAt ctx 0 /\
   source_posBoundCertifiedForest(source_pureKnot mode anyFuel)normalEnv ctx (source_passTable pass) base forest /\
   ALL(source_posLeafKey ctx)(source_posForest forest) /\
   rows=source_posAnnotateForest forest 1 0 /\
   source_lfpTableShape current /\
   source_lfpWidth current=source_lfpMembers current /\
   source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
   GSat S cval normalEnv(source_variableContext base)phi(source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)) /\
   source_boundVariables (source_ctxParams ctx) /\
   source_memberNames (source_passShape pass)=MAP cv_name (source_passFormers pass) /\
   ALL(\cv. cv_lparams cv=source_blockLps (source_passShape pass) /\ source_closedWithParams(source_blockLps (source_passShape pass))(cv_type cv) /\
     ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers pass) /\
   source_generationReady g /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   source_ctxNumParams ctx<=(LENGTH(source_genPrefix g)) /\
   base=APPEND(source_ctxParams ctx)holes /\
   forest=source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests /\
   source_passParams pass=source_ctxParams ctx /\
   genEnv=source_consBlockCtors np(source_passCtors pass)(source_flattenEnv(source_passEnv pass)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\
   source_lfpContainerSupportedState S genEnv next(APPEND blocks[current]) /\
   source_lfpShapeCoverage(APPEND blocks[current]) /\
   source_resultMapM(source_classFormerTy genEnv(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)genEnv g recK(source_bs_recs(source_passShape pass))stream(source_readClasses rd)=INR gens /\
   source_boundVariables base /\
   source_genNumParams g=source_bs_nP(source_passShape pass) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors inputShape)) /\
   source_classesCtors(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)genEnv envR g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR rules /\
   source_lfpCtorSyntaxCoverage genEnv(APPEND blocks[current]) /\
   source_lfpCtorReturnGuardCoverage genEnv(APPEND blocks[current]) /\
   source_lfpCtorResultCoverage genEnv(APPEND blocks[current]) /\
   ALL2(\cs ts. source_posInstDeriv(source_pureKnot mode anyFuel)normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)(source_passCtors pass)forests /\
   ALL(source_posPositiveContainerKey ctx)(source_posForest forest) /\
   source_lfpFullFitMono S current /\
   source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx) ==>
   !P. (!x. st_mem S x(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
    (?d. source_classDecoded S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd) x d /\
     !u. st_mem S u(source_fittedClassPredecessors S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_generatedCall S next genEnv phi(source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd))baseRho(source_callData g rd)prefix) d) ==> P u) ==> P x) ==>
    !x. st_mem S x(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) ==> P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_graph_induction_trace "parameter-map" THEN
  SUBGOAL_THEN `source_storedClassParams S next genEnv phi baseRho prefix g rd=
   source_storedClassParams S cval normalEnv phi baseRho prefix g rd` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_CHECKED_CLASS_PARAMETERS_TRANSFER
     ["env",`normalEnv:kenv`;"out",`genEnv:kenv`;"rho",`baseRho:num->V`;
      "vars",`source_ctxParams ctx`;"r",`source_pureKnot mode anyFuel`;"p",`source_passShape pass`;
      "ctors",`source_passCtors pass`;"ms",`source_passClasses pass`;
      "tys",`MAP cv_type(source_passFormers pass)`;"tbl",`source_passTable pass`;"extra",`delta:num`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_graph_induction_accept "premise";
     DISCH_THEN(source_anyfuel_actual_graph_induction_exact "parameter-map" o REWRITE_RULE[ETA_AX] o REWRITE_RULE[GSYM FUN_EQ_THM])];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_storedClassParams S next genEnv phi baseRho prefix g rd=
   source_storedClassParams S cval normalEnv phi baseRho prefix g rd`] THEN
  source_anyfuel_actual_graph_induction_trace "ambient-induction" THEN
  X_GEN_TAC `P:V->bool` THEN DISCH_THEN(LABEL_TAC "graphStep") THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_INDUCTION []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;USE_THEN "graphStep" ACCEPT_TAC];
   DISCH_THEN(LABEL_TAC "ambientInduction")] THEN
  source_anyfuel_actual_graph_induction_trace "class-coverage" THEN
  X_GEN_TAC `tagged:V` THEN DISCH_TAC THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_CLASS_COVER []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_graph_induction_accept "premise";
   DISCH_THEN(X_CHOOSE_THEN `b:num`(X_CHOOSE_THEN `m:num`(X_CHOOSE_THEN `idx:V`(X_CHOOSE_THEN `y:V` STRIP_ASSUME_TAC))))] THEN
  source_anyfuel_actual_graph_induction_trace "tag-carrier" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_TAG_CARRIER
   ["D",`source_posDatum blocks current rows b`;"psi",`source_posAmbientLevels blocks current rows phi rootPhi b`;
    "frame",`source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b`;
    "caller",`tagged:V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];STRIP_TAC] THEN
  source_anyfuel_actual_graph_induction_trace "final-application" THEN
  USE_THEN "ambientInduction"(MP_TAC o SPECL[`b:num`;`m:num`;`idx:V`;`y:V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_graph_induction_accept "premise";
   DISCH_THEN(MP_TAC o SPEC `tagged:V`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(source_anyfuel_actual_graph_induction_exact "final-result")]]);;
let source_anyfuel_fitted_actual_graph_induction_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_GRAPH_INDUCTION",SOURCE_ANYFUEL_FITTED_ACTUAL_GRAPH_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_graph_induction_theorems;;
