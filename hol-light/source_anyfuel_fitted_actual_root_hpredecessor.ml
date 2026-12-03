(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_fitted_root_all_fields_predecessor;;
open Source_anyfuel_prefix;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
open Source_fitted_candidate_execution;;
open Source_fitted_prepared_root_row;;
open Source_generated_caller_selection;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_generation_ready;;
open Source_nest_context;;
open Source_positivity_ambient_graph_relation;;
open Source_positivity_pass_records;;
open Source_positivity_readback_context;;

let source_anyfuel_actual_root_hpred_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let source_anyfuel_actual_root_hpred_bind v tm =
 SUBGOAL_THEN(mk_exists(v,mk_eq(v,tm)))(X_CHOOSE_THEN v ASSUME_TAC) THENL
  [EXISTS_TAC tm THEN REFL_TAC;ALL_TAC];;

let SOURCE_ANYFUEL_FITTED_ACTUAL_ROOT_HPREDECESSOR = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules G X callerMember callerIdx j fields caller pred.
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
   c_inTupleSpace(st_core S)(source_lfpLevel current rootPhi)(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X /\
   source_lfpFit S current rootPhi initial X callerMember callerIdx j fields /\
   source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)
    (MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd)0 callerMember callerIdx
    (source_lfpInjection current rootPhi callerMember j fields)caller /\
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
    ((owner=0 /\ st_mem S calleeValue(st_app S(X calleeMember)calleeIdx)) \/
     (source_posDepth forest rows 0<source_posDepth forest rows owner /\
      ?frame. source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial (LENGTH(source_genPrefix g)) (source_consValues prefix baseRho) owner
       (c_nestAddOwn(st_core S)G 0(source_lfpWidth current)(source_lfpIndexSpace S current rootPhi initial)X)frame /\
      st_mem S calleeValue(st_app S(source_lfpCarrier S(source_posDatum blocks current rows owner)
       (source_posAmbientLevels blocks current rows phi rootPhi owner)frame calleeMember)calleeIdx)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_root_hpred_bind `callerClass:num` `source_graphCallerTag S caller` THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  (fun goal ->
   let tag=List.find(fun th->try fst(dest_const(fst(strip_comb(concl th))))="source_posAmbientCheckedClassTag" with Failure _->false)(List.map snd(fst goal)) in
   let th=MATCH_MP SOURCE_CHECKED_CLASS_TAG_INDEX(CONJ(ASSUME `SetTheory S`)
    (REWRITE_RULE[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT]tag)) in
   (MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[GSYM(ASSUME `callerClass=source_graphCallerTag S caller`)]th)))goal) THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR]
   (source_anyfuel_actual_root_hpred_spec SOURCE_FITTED_CANDIDATE_EXECUTION
    ["priorBlocks",`blocks:source_lfp_datum list`;"cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;
     "blocks",`APPEND (blocks:source_lfp_datum list)[current]`;"r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;
     "q",`pass:source_block_pass`;"tys",`MAP cv_type(source_passFormers pass)`;
     "k",`callerClass:num`;"xs",`fields:V list`;"psi",`rootPhi:kname->num`;
     "candidate",`initial:num->V`;"idx",`callerIdx:V`;
     "graphParams",`source_storedClassParams S cval normalEnv phi baseRho prefix g rd`;
     "D",`current:source_lfp_datum`;"m",`callerMember:num`;"trueFrame",`initial:num->V`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];
   DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`
     (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))))))] THEN
  SUBGOAL_THEN `callerClass<LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th->if is_const(fst(strip_comb(concl th))) && fst(dest_const(fst(strip_comb(concl th))))="source_classCompatible"
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_CLASS_COMPATIBLE]th)) else failwith "class compatibility");ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_PASS_CALL_CLASS_BOUND
    ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
     "env",`genEnv:kenv`;"tys",`MAP cv_type(source_passFormers pass)`;"k",`callerClass:num`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)(source_genClasses g)` ASSUME_TAC THENL
   [SIMP_TAC[SOURCE_GET_DEFAULT;ASSUME `source_callClass rd callerClass<LENGTH(source_genClasses g)`] THEN
    MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_GENERATED_CALL_CTOR_MEMBER
   ["r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;"p",`source_passShape pass`;
    "tys",`MAP cv_type(source_passFormers pass)`;"k",`callerClass:num`;"ca",`(cv:constant_val,nf:num)`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[ASSUME `source_genNumParams g=source_bs_nP(source_passShape pass)`]
   (SPECL[`g:source_class_gen`;`source_callClass rd callerClass`;`source_callCtor g rd callerClass j`;
    `source_blockK(source_passShape pass)`]SOURCE_READY_CTOR_RANGES)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `normalEnv=source_flattenEnv(source_passEnv pass)`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_FITTED_PREPARED_ROOT_ROW
    ["r",`source_pureKnot mode anyFuel`;"tys",`MAP cv_type(source_passFormers pass)`;
     "generated",`source_genClasses g`;
     "major",`source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor`;
     "m",`callerMember:num`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rowRoots:source_pos_tree list` STRIP_ASSUME_TAC))))] THEN
  SUBGOAL_THEN `source_posRootRecords(source_pureKnot mode anyFuel)normalEnv ctx holes(source_passCtors pass)(source_passTable pass)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM(ASSUME `normalEnv=source_flattenEnv(source_passEnv pass)`)]
     (MATCH_MP (SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`inputShape:source_block_shape`;
       `isRec:bool`;`pass:source_block_pass`]SOURCE_BLOCK_PASS_RECORDED_FORESTS)
      (ASSUME `source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `ctx2:source_nest_ctx`(X_CHOOSE_THEN `holes2:kexpr list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(ctx2:source_nest_ctx)=ctx /\ (holes2:kexpr list)=holes` STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx2,holes2)`) THEN
      REWRITE_TAC[ASSUME `source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes)`;
       injectivity "sum";PAIR_EQ] THEN MESON_TAC[];
      REWRITE_TAC[GSYM(ASSUME `(ctx2:source_nest_ctx)=ctx`);GSYM(ASSUME `(holes2:kexpr list)=holes`)] THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_agreeOff(source_closedHoles(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_hiAt ctx 0))
   (source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)
     (LENGTH(source_genPrefix g))(source_consValues prefix baseRho))
   (source_lfpFrame S current rootPhi initial X)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)
       (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=
      source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`
     SUBST1_TAC THENL [REWRITE_TAC[SOURCE_POS_READBACK;LENGTH];ALL_TAC] THEN
    REWRITE_TAC[
     ASSUME `source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g))(source_consValues prefix baseRho)=
      source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial)`] THEN
    MATCH_MP_TAC SOURCE_FITTED_ROOT_CANDIDATE_AGREEMENT THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ROOT_ALL_FIELDS_PREDECESSOR
   ["D",`current:source_lfp_datum`;"x",`source_callCtor g rd callerClass j`;
    "recOf",`source_classRecOf(source_readClasses rd)gens`;"recLevels",`MAP LParam(cv_lparams(EL callerClass gens))`;
    "rootCandidate",`source_lfpFrame S current rootPhi initial X`;
    "rootReference",`source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx ([]:source_nest_hole list))(source_hiAt ctx 0)
      (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`;
    "cs",`source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)`;
    "css",`source_passCtors pass`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
     REWRITE_TAC[ASSUME `cv_lparams cv=source_lfpLparams current`] THEN REFL_TAC;
     REWRITE_TAC[ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`] THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[ASSUME `callerClass=source_graphCallerTag S caller`] THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;
let source_anyfuel_fitted_actual_root_hpredecessor_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_ROOT_HPREDECESSOR",SOURCE_ANYFUEL_FITTED_ACTUAL_ROOT_HPREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_root_hpredecessor_theorems;;
