(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Set_model_nested_data;;
open Set_model_nested_rel_induction;;
open Set_model_nested_rel_step;;
open Source_anyfuel_fitted_actual_rel_kit;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_fitted_actual_true_decode;;
open Source_anyfuel_prefix;;
open Source_lfp_pinned_clause;;
open Source_positivity_ambient_values;;
open Source_stored_lfp_data;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_INDUCTION = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules P.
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
   source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx) /\
   (!x. st_mem S x(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
    (?d. source_classDecoded S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd) x d /\
     !u. st_mem S u(source_fittedClassPredecessors S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_generatedCall S next genEnv phi(source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd))baseRho(source_callData g rd)prefix) d) ==> P u) ==> P x) ==>
   !b m idx y. b<(1+LENGTH(source_posForest forest)) /\ m<source_lfpWidth(source_posDatum blocks current rows b) /\
    st_mem S idx(source_lfpIndexSpace S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)(source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho) b)m) /\
    st_mem S y(st_app S(source_lfpCarrier S(source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)(source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho) b)m)idx) ==>
    !caller. source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho) (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd) b m idx y caller ==> P caller`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th->
   let parts=CONJUNCTS th in MAP_EVERY ASSUME_TAC parts THEN
   LABEL_TAC "graphStep"(List.hd(List.rev parts))) THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_REL_KIT []) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec C_NEST_REL_INDUCTION
   ["C",`st_core S`;"count",`(1+LENGTH(source_posForest forest))`;"cl",`source_posAmbientClause S cval normalEnv phi rootPhi ctx blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`;"fr",`source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`;
    "dp",`source_posDepth forest rows`;"D",`SUC(source_posForestHeight forest)`;
    "Adm",`source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`;
    "pred",`\(b:num) (m:num) (idx:V) (j:num) (xs:V list) (caller:V). source_fittedClassPredecessors S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_generatedCall S next genEnv phi(source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd))baseRho(source_callData g rd)prefix)(source_graphCallerTag S caller,(j,xs))`;
    "rel",`source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho) (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)(MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd)`;"P",`P:V->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `SetTheory S`) THEN REWRITE_TAC[SET_THEORY] THEN MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[C_NEST_REL_STEP;C_NC_CARRIER;SOURCE_POS_AMBIENT_CLAUSE;SOURCE_LFP_PINNED_DATA;
       GSYM SOURCE_LFP_CARRIER;GSYM st_mem;GSYM st_app] THEN
      MAP_EVERY X_GEN_TAC[`b:num`;`m:num`;`idx:V`;`j:num`;`xs:V list`;`caller:V`] THEN STRIP_TAC THEN
      MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_TRUE_DECODE
       ["D",`source_posDatum blocks current rows b`;"psi",`source_posAmbientLevels blocks current rows phi rootPhi b`;"frame",`source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho) b`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];STRIP_TAC] THEN
      USE_THEN "graphStep"(MP_TAC o SPEC `caller:V`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
        EXISTS_TAC `source_graphCallerTag S caller,(j:num,xs:V list)` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN(fun th->ACCEPT_TAC(REWRITE_RULE[C_NC_CARRIER;SOURCE_POS_AMBIENT_CLAUSE;
     SOURCE_LFP_PINNED_DATA;GSYM SOURCE_LFP_CARRIER;GSYM st_mem;GSYM st_app]th))]);;
let source_anyfuel_fitted_actual_ambient_induction_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_INDUCTION",SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_ambient_induction_theorems;;
