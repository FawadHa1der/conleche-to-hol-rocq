(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Set_model_nested_indices;;
open Source_anyfuel_fitted_node_all_fields_predecessor;;
open Source_anyfuel_positivity_ambient_candidate_execution;;
open Source_anyfuel_positivity_ambient_fixed_indices;;
open Source_anyfuel_positivity_expansion_forest_contexts;;
open Source_anyfuel_positivity_expansion_indexed_context;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
open Source_fitted_candidate_node_execution;;
open Source_generated_caller_selection;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_generation_ready;;
open Source_hole_assignments;;
open Source_hole_frames;;
open Source_nest_context;;
open Source_nested_image_closure;;
open Source_nested_range;;
open Source_parameter_key_context;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_graph_relation;;
open Source_positivity_ambient_values;;
open Source_positivity_bound_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_forest_stack_range;;
open Source_positivity_group_readback_agreement;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_node_stage_metadata;;
open Source_positivity_owner_domain;;
open Source_positivity_readback_context;;
open Source_positivity_selected_datum;;
open Source_positivity_tree;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_syntax_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_state;;

let source_anyfuel_actual_node_hpred_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let source_anyfuel_actual_node_hpred_bind v tm =
 SUBGOAL_THEN(mk_exists(v,mk_eq(v,tm)))(X_CHOOSE_THEN v ASSUME_TAC) THENL
  [EXISTS_TAC tm THEN REFL_TAC;ALL_TAC];;

let source_anyfuel_actual_node_hpred_trace label goal =
 Printf.printf "[ACTUAL NODE HPRED STEP] %s\n%!" label; ALL_TAC goal;;

let SOURCE_ANYFUEL_FITTED_ACTUAL_NODE_HPREDECESSOR = prove
 (`!S cval normalEnv phi rootPhi baseRho g rd prefix next genEnv declarations. !oldCalls:source_calls. !pins fe mode anyFuel inputShape isRec pass native ctx current holes initial blocks forest forests rows base initialBase delta np recK stream gens priorval iws outs envR rules G X callerMember callerIdx j fields caller pred b node D psi trueFrame rho.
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
   1<=b /\ b<1+LENGTH(source_posForest forest) /\
   node=source_posIndexedNode rows b /\ D=source_posDatum blocks current rows b /\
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  source_anyfuel_actual_node_hpred_bind `callerClass:num` `source_graphCallerTag S caller` THEN
  source_anyfuel_actual_node_hpred_trace "start" THEN
  SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape pass)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_lfpNames current=source_ctxNames ctx`;
     ASSUME `source_ctxNames ctx=source_memberNames(source_passShape pass)`];ALL_TAC] THEN
  SUBGOAL_THEN `psi=Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`;
     SOURCE_POS_AMBIENT_LEVELS;ASSUME `~(b=0)`;
     GSYM(ASSUME `D=source_posDatum blocks current rows b`);GSYM(ASSUME `node=source_posIndexedNode rows b`)];ALL_TAC] THEN
  (fun goal ->
   let tag=List.find(fun th->try fst(dest_const(fst(strip_comb(concl th))))="source_posAmbientCheckedClassTag" with Failure _->false)(List.map snd(fst goal)) in
   let th=MATCH_MP SOURCE_CHECKED_CLASS_TAG_INDEX(CONJ(ASSUME `SetTheory S`)
    (REWRITE_RULE[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;
     GSYM(ASSUME `D=source_posDatum blocks current rows b`);
     GSYM(ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`);
     GSYM(ASSUME `trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b`)]tag)) in
   (MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[
    GSYM(ASSUME `callerClass=source_graphCallerTag S caller`);SOURCE_POS_ANCESTOR;ASSUME `~(b=0)`;
    GSYM(ASSUME `node=source_posIndexedNode rows b`)]th)))goal) THEN
  source_anyfuel_actual_node_hpred_trace "execution" THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR]
   (source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_POS_AMBIENT_CANDIDATE_EXECUTION
    ["priorBlocks",`blocks:source_lfp_datum list`;"blocks",`APPEND (blocks:source_lfp_datum list)[current]`;
     "r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
     "tys",`MAP cv_type(source_passFormers pass)`;"k",`callerClass:num`;"xs",`fields:V list`;
     "candidate",`rho:num->V`;"idx",`callerIdx:V`;"m",`callerMember:num`;
     "graphParams",`source_storedClassParams S cval normalEnv phi baseRho prefix g rd`;
     "tbl",`source_passTable pass`;"roots",`forest:source_pos_tree list`;
     "dt",`LENGTH(source_genPrefix g)`;"target",`source_consValues (prefix:V list) baseRho`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];
   DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`
     (X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))))))] THEN
  source_anyfuel_actual_node_hpred_trace "fixed-indices" THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `D=source_posDatum blocks current rows b`);
    GSYM(ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`);
    GSYM(ASSUME `trueFrame=source_posTrueFrame S cval normalEnv phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b`)]
   (source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_POS_AMBIENT_FIXED_INDICES
    ["env",`normalEnv:kenv`;"params",`initial:num->V`;"tbl",`source_passTable pass`;
     "roots",`forest:source_pos_tree list`;"dt",`LENGTH(source_genPrefix g)`;
     "target",`source_consValues (prefix:V list) baseRho`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi rho)X` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`st_core S`;`source_lfpLevel D psi`;`source_lfpWidth D`;
     `source_lfpIndexSpace S D psi rho`;`source_lfpIndexSpace S D psi trueFrame`]C_NEST_INDEX_SPACES) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->REWRITE_TAC[SPEC `X:num->V`(CONJUNCT1 th)]) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "indexed-context" THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_POS_EXPANSION_INDEXED_CONTEXT
   ["env",`normalEnv:kenv`;"tbl",`source_passTable pass`;"roots",`forest:source_pos_tree list`;
    "dt",`LENGTH(source_genPrefix g)`;"target",`source_consValues (prefix:V list) baseRho`;"t",`node:source_pos_tree`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `MEM node(source_posForest forest)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`forest:source_pos_tree list`;`b:num`]SOURCE_POS_INDEXED_NODE_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM(ASSUME `rows=source_posAnnotateForest forest 1 0`);
      GSYM(ASSUME `node=source_posIndexedNode rows b`)] THEN DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  (MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST;
    SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST]
   (ASSUME `source_posBoundCertifiedForest(source_pureKnot mode anyFuel)normalEnv ctx(source_passTable pass)base forest`)))) THEN
  SUBGOAL_THEN `source_posInstNode ctx node` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC `node:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
     (ASSUME `ALL(source_posInstNode ctx)(source_posForest forest)`))) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "admissible-sigma" THEN
  MP_TAC(REWRITE_RULE[SOURCE_POS_AMBIENT_NODE_ADMISSIBLE;ASSUME `~(b=0)`;SOURCE_POS_ANCESTOR;
    GSYM(ASSUME `node=source_posIndexedNode rows b`)]
   (ASSUME `source_posAmbientNodeAdmissible S cval normalEnv phi rootPhi ctx base blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b G rho`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `sigma:num->V` STRIP_ASSUME_TAC) THEN
  (MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES;
    SOURCE_POS_ANCESTOR;ASSUME `~(b=0)`;GSYM(ASSUME `node=source_posIndexedNode rows b`)]
   (ASSUME `source_posAmbientAdmissibleValues S cval normalEnv phi rootPhi ctx base blocks current rows initial
    (LENGTH(source_genPrefix g))(source_consValues prefix baseRho)b G sigma`)))) THEN
  SUBGOAL_THEN `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey node))` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `D=source_posDatum blocks current rows b`;SOURCE_POS_DATUM;ASSUME `~(b=0)`;
     GSYM(ASSUME `node=source_posIndexedNode rows b`)];ALL_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "candidate-context" THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_POS_EXPANSION_FOREST_CONTEXTS
   ["env",`normalEnv:kenv`;"tbl",`source_passTable pass`;"roots",`forest:source_pos_tree list`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(MP_TAC o SPEC `node:source_pos_tree`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM(ASSUME `D=source_storedDatum(APPEND blocks[current])(source_keyName(source_posKey node))`)] THEN
    DISCH_THEN(fun th->MP_TAC(SPEC `sigma:num->V`(List.nth(CONJUNCTS th)3))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]]] THEN
  source_anyfuel_actual_node_hpred_trace "caller-row-bounds" THEN
  SUBGOAL_THEN `callerClass<LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th->if is_const(fst(strip_comb(concl th))) && fst(dest_const(fst(strip_comb(concl th))))="source_classCompatible"
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_CLASS_COMPATIBLE]th)) else failwith "class compatibility");ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
   (source_anyfuel_actual_node_hpred_spec SOURCE_PASS_CALL_CLASS_BOUND
    ["r",`source_pureKnot mode anyFuel`;"p",`inputShape:source_block_shape`;"q",`pass:source_block_pass`;
     "env",`genEnv:kenv`;"tys",`MAP cv_type(source_passFormers pass)`;"k",`callerClass:num`])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor)(source_genClasses g)` ASSUME_TAC THENL
   [SIMP_TAC[SOURCE_GET_DEFAULT;ASSUME `source_callClass rd callerClass<LENGTH(source_genClasses g)`] THEN
    MATCH_MP_TAC MEM_EL THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_GENERATED_CALL_CTOR_MEMBER
   ["r",`source_pureKnot mode anyFuel`;"env",`genEnv:kenv`;"p",`source_passShape pass`;
    "tys",`MAP cv_type(source_passFormers pass)`;"k",`callerClass:num`;"ca",`(cv:constant_val,nf:num)`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[ASSUME `source_genNumParams g=source_bs_nP(source_passShape pass)`]
   (SPECL[`g:source_class_gen`;`source_callClass rd callerClass`;`source_callCtor g rd callerClass j`;
    `source_blockK(source_passShape pass)`]SOURCE_READY_CTOR_RANGES)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "coverage" THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D normalEnv /\
   source_lfpCtorSyntax D normalEnv /\ source_lfpCtorReturnGuards D normalEnv /\
   source_lfpCtorResults D normalEnv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval normalEnv` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_SHAPE_COVERAGE](ASSUME `source_lfpShapeCoverage blocks`)));
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CONSTRUCTOR_COVERAGE](ASSUME `source_lfpConstructorCoverage S normalEnv blocks`)));
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_SYNTAX_COVERAGE](ASSUME `source_lfpCtorSyntaxCoverage normalEnv blocks`)));
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE](ASSUME `source_lfpCtorReturnGuardCoverage normalEnv blocks`)));
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_RESULT_COVERAGE](ASSUME `source_lfpCtorResultCoverage normalEnv blocks`)));
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_NAME_COVERAGE](ASSUME `source_lfpNameCoverage normalEnv cval blocks`)))] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(source_lfpNames D)` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_LFP_TABLE_SHAPE](ASSUME `source_lfpTableShape D`)));ALL_TAC] THEN
  (MAP_EVERY ASSUME_TAC(CONJUNCTS(REWRITE_RULE[SOURCE_LFP_FORMER_RECORD]
   (ASSUME `source_lfpFormerRecord S D normalEnv cval`)))) THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_POS_NODE_LEVEL_ARITY
   ["env",`normalEnv:kenv`;"r",`source_pureKnot mode anyFuel`;"t",`node:source_pos_tree`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "node-execution" THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_FITTED_CANDIDATE_NODE_EXECUTION
   ["env",`normalEnv:kenv`;"out",`genEnv:kenv`;"r",`source_pureKnot mode anyFuel`;"t",`node:source_pos_tree`;
    "m",`callerMember:num`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN REWRITE_TAC[ASSUME `!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)`];
   DISCH_THEN(X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC)] THEN
  source_anyfuel_actual_node_hpred_trace "stack-range" THEN
  SUBGOAL_THEN `source_nestStackRange ctx(source_posAnc node)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_POS_FOREST_STACK_RANGE
     ["r",`source_pureKnot mode anyFuel`;"env",`normalEnv:kenv`;"roots",`forest:source_pos_tree list`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(fun th->MATCH_MP_TAC(SPEC `node:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]th))) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_keyArgs(source_posKey node)) /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))` STRIP_ASSUME_TAC THENL
   [MP_TAC(List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_POS_NODE_FRAME](ASSUME `source_posNodeFrame(source_pureKnot mode anyFuel)normalEnv ctx node`)))3) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestStackClosed(source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)) /\
   source_nestStackRange ctx(source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[SOURCE_POS_GROUP_STACK] THENL
     [MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_CLOSED;MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_RANGE] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "group-agreement" THEN
  MP_TAC(source_anyfuel_actual_node_hpred_spec SOURCE_POS_GROUP_READBACK_AGREEMENT
   ["env",`normalEnv:kenv`;"prog",`source_posAnc node`;"dt",`LENGTH(source_genPrefix g)`;
    "target",`source_consValues (prefix:V list) baseRho`;"us",`source_keyLevels(source_posKey node)`;
    "ds",`source_keyArgs(source_posKey node)`;"grp",`source_posGroup node`;
    "vars",`source_posStackVariables ctx(source_posAnc node)base`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN REWRITE_TAC[ASSUME `!name. MEM name(MAP FST(source_posGroup node)) <=> MEM name(source_lfpNames D)`];
   REWRITE_TAC[SOURCE_POS_READBACK;SOURCE_POS_GROUP_STACK_HI] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node))
    (source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)))
   (source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx
     (source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)))
    (source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node))(LENGTH(source_genPrefix g))(source_consValues prefix baseRho))
   (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
     (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma)X(source_posGroup node))sigma)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th->try if fst(dest_const(fst(strip_comb(concl th))))="source_agreeOff" &&
      fst(dest_const(fst(strip_comb(List.nth(snd(strip_comb(concl th)))1))))="source_consValues"
      then MP_TAC th else failwith "group agreement" with Failure _->failwith "group agreement") THEN
    REWRITE_TAC[SOURCE_AGREE_OFF] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv,nf)(source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_RUN]
     (ASSUME `source_nthOption(source_majorCtors(source_getDefault(source_genClasses g)(source_callClass rd callerClass)source_defaultMajor))j=SOME(cv,nf)`)) THEN
    MESON_TAC[MEM_EL];ALL_TAC] THEN
  source_anyfuel_actual_node_hpred_trace "all-fields" THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `psi=Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))`);
    GSYM(ASSUME `rho=source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma`)]
   (source_anyfuel_actual_node_hpred_spec SOURCE_ANYFUEL_FITTED_NODE_ALL_FIELDS_PREDECESSOR
    ["x",`source_callCtor g rd callerClass j`;"recOf",`source_classRecOf(source_readClasses rd)gens`;
     "recLevels",`MAP LParam(cv_lparams(EL callerClass gens))`;
     "stack",`source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)`;
     "hi",`source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node)`;
     "nodeCandidate",`source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node)))
       (source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma)X(source_posGroup node))sigma`;
     "nodeReference",`source_readbackFrame S cval normalEnv phi(source_nestHoleImg ctx
       (source_posGroupStack ctx(source_posAnc node)(source_keyLevels(source_posKey node))(source_keyArgs(source_posKey node))(source_posGroup node)))
      (source_hiAt ctx(LENGTH(source_posAnc node))+LENGTH(source_posGroup node))(LENGTH(source_genPrefix g))(source_consValues prefix baseRho)`])) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (fun goal -> try (FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
     REWRITE_TAC[ASSUME `callerClass=source_graphCallerTag S caller`] THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[ASSUME `psi=source_posAmbientLevels blocks current rows phi rootPhi b`;
       SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_LEVELS;ASSUME `~(b=0)`] THEN REFL_TAC;
     REWRITE_TAC[ASSUME `psi=Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey node))`;
       ASSUME `rho=source_groupKeyFrame S cval normalEnv phi(source_hiAt ctx(LENGTH(source_posAnc node)))(source_keyArgs(source_posKey node))sigma`] THEN FIRST_ASSUM ACCEPT_TAC])goal with Failure msg ->
      Printf.printf "[ACTUAL NODE HPRED RESIDUAL] %s\n%s\n%!" msg (string_of_term(snd goal)); failwith msg);
    DISCH_THEN ACCEPT_TAC]);;
let source_anyfuel_fitted_actual_node_hpredecessor_theorems=[
 "SOURCE_ANYFUEL_FITTED_ACTUAL_NODE_HPREDECESSOR",SOURCE_ANYFUEL_FITTED_ACTUAL_NODE_HPREDECESSOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_node_hpredecessor_theorems;;
