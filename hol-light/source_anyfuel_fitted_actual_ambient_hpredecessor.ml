(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_actual_node_hpredecessor;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_prefix;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_selected_datum;;

let source_anyfuel_actual_ambient_hpred_trace label goal =
 Printf.printf "[AMBIENT HPRED STEP] %s\n%!" label; ALL_TAC goal;;

let source_anyfuel_actual_ambient_hpred_accept label goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[AMBIENT HPRED RESIDUAL] %s: %s\n%s\n%!" label msg (string_of_term(snd goal)); failwith msg;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_HPREDECESSOR = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules G X callerMember callerIdx j fields caller pred b D psi trueFrame rho.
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
   b<1+LENGTH(source_posForest forest) /\
   D=source_posDatum blocks current rows b /\
   psi=source_posAmbientLevels blocks current rows phi rootPhi b /\
   trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b /\
   source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b G rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi trueFrame)X /\
   source_lfpFit S D psi rho X callerMember callerIdx j fields /\
   source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)
    (MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd)b callerMember callerIdx
    (source_lfpInjection D psi callerMember j fields)caller /\
   st_mem S pred(source_fittedClassPredecessors S (LENGTH(source_readClasses rd)) (source_storedClassData(APPEND blocks[current])g rd) (source_storedClassLevels(APPEND blocks[current])g rd phi) (source_storedClassParams S cval normalEnv phi baseRho prefix g rd) (source_storedClassMember(APPEND blocks[current])g rd)
    (source_generatedCall S next genEnv phi (source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd)) baseRho(source_callData g rd)prefix)(source_graphCallerTag S caller,(j,fields))) ==>
   ?owner calleeMember calleeIdx calleeValue.
    owner<1+LENGTH(source_posForest forest) /\
    calleeMember<source_lfpWidth(source_posDatum blocks current rows owner) /\
    st_mem S calleeIdx(source_lfpIndexSpace S(source_posDatum blocks current rows owner)
     (source_posAmbientLevels blocks current rows phi rootPhi owner)
     (source_posTrueFrame S cval normalEnv phi ctx rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner)calleeMember) /\
    source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)
     (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
     (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
     (source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv (source_passShape pass)(MAP cv_type (source_passFormers pass))
     (source_storedClassMajor g rd)owner calleeMember calleeIdx calleeValue pred /\
    ((owner=b /\ st_mem S calleeValue(st_app S(X calleeMember)calleeIdx)) \/ G owner calleeMember calleeIdx calleeValue \/
     (source_posDepth forest rows b<source_posDepth forest rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner
       (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
        (source_lfpIndexSpace S D psi(source_posTrueFrame S cval normalEnv phi ctx rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) b))X)frame /\
      st_mem S calleeValue(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)
       (source_posAmbientLevels blocks current rows phi rootPhi owner)frame calleeMember)calleeIdx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `b=0` THENL
   [UNDISCH_TAC `b=0` THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(D:source_lfp_datum)=current` SUBST_ALL_TAC THENL
     [REWRITE_TAC[ASSUME `D=source_posDatum blocks current rows 0`;SOURCE_POS_DATUM];ALL_TAC] THEN
    SUBGOAL_THEN `(psi:kname->num)=rootPhi` SUBST_ALL_TAC THENL
     [REWRITE_TAC[ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi 0`;SOURCE_POS_AMBIENT_LEVELS];ALL_TAC] THEN
    SUBGOAL_THEN `(trueFrame:num->V)=initial` SUBST_ALL_TAC THENL
     [REWRITE_TAC[ASSUME `trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)0`;
       SOURCE_POS_TRUE_FRAME];ALL_TAC] THEN
    SUBGOAL_THEN `(rho:num->V)=initial` SUBST_ALL_TAC THENL
     [MP_TAC(ASSUME `source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial
       (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)0 G rho`) THEN
      REWRITE_TAC[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE];ALL_TAC] THEN
    source_anyfuel_actual_ambient_hpred_trace "root-inputs" THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_ROOT_HPREDECESSOR []) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_ambient_hpred_accept "root-input";
     DISCH_THEN(X_CHOOSE_THEN `owner:num`(X_CHOOSE_THEN `calleeMember:num`
      (X_CHOOSE_THEN `calleeIdx:V`(X_CHOOSE_THEN `calleeValue:V`
       (fun th->MAP_EVERY ASSUME_TAC(CONJUNCTS th))))))] THEN
    source_anyfuel_actual_ambient_hpred_trace "root-output" THEN
    MAP_EVERY EXISTS_TAC[`owner:num`;`calleeMember:num`;`calleeIdx:V`;`calleeValue:V`] THEN
    REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
     MATCH_MP_TAC(TAUT `(a \/ c) ==> (a \/ b \/ c)`) THEN
     REWRITE_TAC[SOURCE_POS_TRUE_FRAME] THEN source_anyfuel_actual_ambient_hpred_accept "root-origin"];
    SUBGOAL_THEN `1<=b` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
    source_anyfuel_actual_ambient_hpred_trace "nonroot-inputs" THEN
    MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_NODE_HPREDECESSOR
     ["node",`source_posIndexedNode rows b`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[REFL_TAC;source_anyfuel_actual_ambient_hpred_accept "nonroot-input"];DISCH_THEN ACCEPT_TAC]]);;
let source_anyfuel_fitted_actual_ambient_hpredecessor_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_HPREDECESSOR",SOURCE_ANYFUEL_FITTED_ACTUAL_AMBIENT_HPREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_ambient_hpredecessor_theorems;;
