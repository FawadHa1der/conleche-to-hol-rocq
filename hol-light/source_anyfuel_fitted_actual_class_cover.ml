(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_generated_arities;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_prefix;;
open Source_block_ambient_graph_relation_cover;;
open Source_block_telescope;;
open Source_class_seed_bindings;;
open Source_ctor_access;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_major_ctor_source;;
open Source_nest_context;;
open Source_positivity_bound_seed_certificate;;
open Source_positivity_instantiated_pass;;
open Source_positivity_prepared_forest;;
open Source_stored_current_datum;;

let source_anyfuel_actual_class_cover_trace label goal =
 Printf.printf "[ACTUAL CLASS COVER STEP] %s\n%!" label; ALL_TAC goal;;

let source_anyfuel_actual_class_cover_accept label goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL CLASS COVER RESIDUAL] %s: %s\n%s\n%!" label msg(string_of_term(snd goal));failwith msg;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_CLASS_COVER = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules tagged.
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
   st_mem S tagged(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)) ==>
   ?b m idx y. b<1+LENGTH(source_posForest forest) /\
    source_posAmbientCheckedClassTag S cval normalEnv phi rootPhi ctx blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)
    (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S cval normalEnv phi baseRho prefix g rd)
    (source_storedClassMember(APPEND blocks[current])g rd)(source_pureKnot mode anyFuel)genEnv(source_passShape pass)
    (MAP cv_type(source_passFormers pass))(source_storedClassMajor g rd)b m idx y tagged`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_class_cover_trace "accepted-seeds" THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `normalEnv=source_flattenEnv(source_passEnv pass)`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_INST_FORESTS
    ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`])) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `ctx2:source_nest_ctx`(X_CHOOSE_THEN `holes2:kexpr list` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `(ctx2:source_nest_ctx)=ctx /\ (holes2:kexpr list)=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [MP_TAC(ASSUME `source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx2,holes2)`) THEN
    REWRITE_TAC[ASSUME `source_blockNestCtx(source_passShape pass)(source_passFormers pass)(Env_find normalEnv)=INR(ctx,holes)`;
     injectivity "sum";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `base=APPEND(source_ctxParams ctx)holes`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_CLASS_SEEDS_BINDINGS
    ["r",`source_pureKnot mode anyFuel`;"env",`normalEnv:kenv`;"stored",`normalEnv:kenv`;
     "p",`source_passShape pass`;"cvs",`source_passFormers pass`;"ctors",`source_passCtors pass`;
     "ms",`source_passClasses pass`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_class_cover_accept "seed-bindings";DISCH_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_POS_BOUND_SEEDS_CERTIFIED
   ["seeds",`source_classSeeds ctx holes(source_passClasses pass)`;"r",`source_pureKnot mode anyFuel`;
    "env",`normalEnv:kenv`;"tbl",`source_passTable pass`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_class_cover_accept "seed-selection";STRIP_TAC] THEN
  SUBGOAL_THEN `forest=APPEND(source_flat forests)
   (MAP(\seed. source_posBoundSeedNode(source_pureKnot mode anyFuel)normalEnv ctx(source_passTable pass)base(FST seed))
    (source_classSeeds ctx holes(source_passClasses pass)))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `forest=source_posAcceptedForest(source_pureKnot mode anyFuel)pass ctx holes forests`;
     SOURCE_POS_ACCEPTED_FOREST;GSYM(ASSUME `normalEnv=source_flattenEnv(source_passEnv pass)`);
     GSYM(ASSUME `base=APPEND(source_ctxParams ctx)holes`)];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  source_anyfuel_actual_class_cover_trace "actual-class-metadata" THEN
  SUBGOAL_THEN `!c. c<LENGTH(source_readClasses rd) ==>
   MEM(source_storedClassMajor g rd c)(source_genClasses g) /\
   (~(source_majorMember(source_storedClassMajor g rd c)=NONE) ==>
    source_storedClassData(APPEND blocks[current])g rd c=current) /\
   LENGTH(source_majorArgs(source_storedClassMajor g rd c))=
    LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c))` ASSUME_TAC THENL
   [X_GEN_TAC `c:num` THEN DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
     (source_anyfuel_actual_root_hpred_spec SOURCE_PASS_CALL_CLASS_BOUND
      ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
       "env",`genEnv:kenv`;"tys",`MAP cv_type(source_passFormers pass)`;"k",`c:num`])) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_class_cover_accept "class-bound";DISCH_TAC] THEN
    SUBGOAL_THEN `MEM(source_storedClassMajor g rd c)(source_genClasses g)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR] THEN
      SIMP_TAC[SOURCE_GET_DEFAULT;ASSUME `source_callClass rd c<LENGTH(source_genClasses g)`] THEN
      MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
     (source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES
      ["priorBlocks",`blocks:source_lfp_datum list`;"cval",`next:kname->(kname->num)->V`;"env",`genEnv:kenv`;
       "blocks",`APPEND (blocks:source_lfp_datum list)[current]`;"p",`inputShape:source_block_shape`;
       "q",`pass:source_block_pass`;"tys",`MAP cv_type(source_passFormers pass)`;"k",`c:num`])) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];STRIP_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_TAC THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_CTOR_SOURCE
     ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
      "env",`genEnv:kenv`;"tys",`MAP cv_type(source_passFormers pass)`;"ms",`source_genClasses g`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_class_cover_accept "ctor-source";DISCH_TAC] THEN
    SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv pass))(source_passShape pass)
     (source_passCtors pass)(source_storedClassMajor g rd c)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th->MATCH_MP_TAC(SPEC `source_storedClassMajor g rd c`(REWRITE_RULE[GSYM ALL_MEM]th))) THEN
      FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(ISPEC `source_majorMember(source_storedClassMajor g rd c)`(cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(ASSUME `source_majorCtorSource(source_flattenEnv(source_passEnv pass))(source_passShape pass)
     (source_passCtors pass)(source_storedClassMajor g rd c)`) THEN
    REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;ASSUME `source_majorMember(source_storedClassMajor g rd c)=SOME i`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `MEM(source_majorInd(source_storedClassMajor g rd c))(source_ctxNames ctx)` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`] THEN
      MP_TAC(ASSUME `source_nthOption(source_memberNames(source_passShape pass))i=SOME(source_majorInd(source_storedClassMajor g rd c))`) THEN
      REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_STORED_CLASS_DATA] THEN MATCH_MP_TAC SOURCE_STORED_DATUM_FRESH_APPEND THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_flattenEnv fe`;`priorval:kname->(kname->num)->V`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPEC `source_majorInd(source_storedClassMajor g rd c)`(REWRITE_RULE[GSYM ALL_MEM]
       (ASSUME `ALL(\name. Env_find(source_flattenEnv fe)name=NONE)(source_ctxNames ctx)`))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
      REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`] THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  source_anyfuel_actual_class_cover_trace "finite-coverage" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_AMBIENT_GRAPH_RELATION_COVER
   ["r",`source_pureKnot mode anyFuel`;"env",`normalEnv:kenv`;"stored",`normalEnv:kenv`;"p",`source_passShape pass`;
    "cvs",`source_passFormers pass`;"ctors",`source_passCtors pass`;"classes",`source_passClasses pass`;
    "tbl",`source_passTable pass`;"tys",`MAP cv_type(source_passFormers pass)`;
    "generated",`source_genClasses g`;"front",`source_flat(forests:(source_pos_tree list)list)`;"roots",`forest:source_pos_tree list`;
    "rho",`baseRho:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_class_cover_accept "coverage";DISCH_THEN ACCEPT_TAC]);;
let source_anyfuel_fitted_actual_class_cover_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_CLASS_COVER",SOURCE_ANYFUEL_FITTED_ACTUAL_CLASS_COVER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_class_cover_theorems;;
