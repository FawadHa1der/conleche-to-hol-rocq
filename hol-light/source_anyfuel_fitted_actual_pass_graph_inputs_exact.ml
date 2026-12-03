(* Separate source repair: derive reverse abbreviation equations; every
   explicit premise access uses an actual local theorem, never bare ASSUME.
   Original fixed-core and arbitrary-fuel drafts remain unchanged.
   This separate arbitrary-fuel source is uncompiled and unsealed. *)
(* Source-only extraction of every concrete premise of the preserved arbitrary-fuel fifth-law
   theorem from the actual accepted pass. No static-package callback is added.
   This unit is uncompiled/unsealed; the original endpoint is unchanged. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_context_exact;;
open Source_anyfuel_container_history_recursive_graph_inputs;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_anyfuel_container_history_services;;
open Source_container_history_services;;
open Source_container_static_state;;
open Source_container_lfp_state;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_container_history_recursive_ctor_model;;
open Source_anyfuel_container_history_accepted_operator_bounds;;
open Source_container_history_accepted_operator_bounds;;
open Source_generation_parameter_closure;;
open Source_resolution_fields;;
open Source_ctor_retained_names;;
open Source_ctor_installer_fresh;;
open Source_ctor_model_fold;;
open Source_recorded_former_context;;
open Source_block_constructors;;
open Source_block_shape;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_results;;
open Source_anyfuel_container_history_accepted_recursive_former_state;;
open Source_anyfuel_container_history_accepted_recursive_full_fit;;
open Source_anyfuel_fitted_actual_pass_root_inputs;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_fitted_prior_records_at_roots_exact;;
open Source_eta_names_block;;
open Source_block_seed_run;;
open Source_pass_major_openers;;
open Source_block_parameter_frames;;
open Source_block_crest;;
open Source_anyfuel_positivity_supported_pass_forest;;
open Source_positivity_certified_support;;
open Source_positivity_prepared_forest;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_lfp_shape;;
open Source_positivity_pass_binding_inputs;;
open Source_normal_pass_scope;;
open Source_range_pass_state;;
open Source_block_range_context;;
open Source_positivity_frames;;
open Source_container_former_scope;;
open Source_stored_prior_records;;
open Source_projected_member_metadata;;
open Source_pass_former_caps;;
open Source_former_positions;;
open Source_fitted_actual_pass_parameter_shape;;
open Source_retained_variable_context;;
open Source_hole_telescope;;
open Source_recursive_frame_shift;;
open Source_accepted_candidate;;
open Source_former_results;;
open Source_block_bindings;;
open Source_block_decl_scope;;
open Source_nest_records;;
open Source_former_fold;;
open Source_nest_context;;
open Source_stored_lfp_signature;;
open Source_canonical_context;;
open Source_block_telescope;;
open Source_anyfuel_nonrecursive_former_install;;
open Source_nonrecursive_former_install;;
open Source_declaration_checks;;
open Source_resolution_reading;;
open Source_recorded_operator_bounds;;
let source_anyfuel_actual_pass_static_native th =
 source_anyfuel_actual_root_hpred_spec th
  ["cval",`priorval:kname->(kname->num)->V`;"env",`source_flattenEnv base`;"r",`source_pureKnot mode anyFuel`;"cr",`source_pureKnot mode anyFuel`;
   "isRec",`source_blockRawRec p`;"out",`normalEnv:kenv`;"cvs",`source_passFormers q`;
   "p1",`source_passShape q`;"css",`source_passCtors q`;"sorts",`source_passSorts q`;
   "iws",`source_positiveIndexLevels`;"allouts",`outs:((source_nest_kind list#kexpr)list)list`;
   "rootst",`st:source_nest_state`];;
let source_anyfuel_actual_pass_static_trace label goal =
 Printf.printf "[ACTUAL PASS STATIC INPUTS STEP] %s\n%!" label; ALL_TAC goal;;
let source_anyfuel_actual_pass_static_accept goal =
 try FIRST_ASSUM ACCEPT_TAC goal with Failure msg ->
  Printf.printf "[ACTUAL PASS STATIC INPUTS RESIDUAL] %s\n%!" (string_of_term(snd goal));failwith msg;;
let SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT = prove
 (`!S priorval ds pins base p mode anyFuel q blocks nested block generated.
   source_genRecCheck(source_pureKnot mode anyFuel)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR generated /\
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockPass(source_pureKnot mode anyFuel)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st g stream gens.
    (source_blockRawRec p <=> source_blockRawRec(source_passShape q)) /\
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_containerHistoryInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S priorval(source_flattenEnv base)
      (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_classesNfs (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_classRecTysOk (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk (source_pureKnot mode anyFuel) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR generated
    /\ (!phi baseRho prefix.
      let normalEnv=source_flattenEnv(source_passEnv q) in
      let cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
      let next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs in
      let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv in
      let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs in
      let rd=source_passReading q in
      let rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) in
      let initial=source_consValues(source_take(LENGTH(source_ctxParams ctx))prefix)baseRho in
      source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
      ?forests. let forest=source_posAcceptedForest(source_pureKnot mode anyFuel)q ctx hs forests in
      let rows=source_posAnnotateForest forest 1 0 in
      source_retainedNames cval normalEnv next genEnv /\
      normalEnv=source_flattenEnv(source_passEnv q) /\
      rd=source_passReading q /\
      source_anyFuelPrefix ds pins base /\
      source_checkBlockPass(source_pureKnot mode anyFuel)base p (source_blockRawRec p)=INR q /\
      source_natCertified S cval normalEnv /\
      source_wfCertified S cval normalEnv /\
      source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)(source_passClasses q)=INR (source_genClasses g) /\
      SetTheory S /\
      source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel) /\
      source_whnfFrames(source_pureKnot mode anyFuel)normalEnv /\
      (!t. LENGTH(source_majorOpeners(source_getDefault (source_genClasses g) t source_defaultMajor))<=
    source_bs_nP(source_passShape q)+source_blockK(source_passShape q)) /\
      ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
      source_ctxNumParams ctx<=LENGTH(source_genPrefix g) /\
      source_memberNames(source_passShape q)=source_ctxNames ctx /\
      source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval normalEnv /\
      source_nameNodup(source_lfpLparams current) /\
      source_lfpNames current=source_ctxNames ctx /\
      source_lfpLparams current=source_ctxLps ctx /\
      LENGTH(source_lfpParams current)=LENGTH(source_ctxParams ctx) /\
      rootPhi=Level_substFn phi(source_lfpLparams current)(MAP LParam(source_lfpLparams current)) /\
      source_lfpParamSat S current rootPhi initial /\
      source_ctxNames ctx=source_memberNames (source_passShape q) /\
      LENGTH(source_ctxNames ctx)=LENGTH(hs:kexpr list) /\
      source_hiAt ctx 0=LENGTH(APPEND(source_ctxParams ctx)hs) /\
      source_boundVariables(APPEND(source_ctxParams ctx)hs) /\
      GradedEnvModel S(source_flattenEnv base)priorval /\
      (!psi. source_callsSound S priorval(source_flattenEnv base)psi(source_pureKnot mode anyFuel)) /\
      source_blockLevelParams p /\
      source_nameNodup(source_memberNames p) /\
      source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find normalEnv)=INR(ctx,hs) /\
      cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels
    (source_passShape q)outs(source_passFormers q) /\
      current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs /\
      ALL(\e. source_fvarRange(source_nfType e)<=source_bs_nP(source_passShape q)+source_blockK(source_passShape q))(source_passTable q) /\
      ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)(source_passFormers q) /\
      source_lfpLparams current=source_blockLps (source_passShape q) /\
      LENGTH(source_lfpParams current)=source_bs_nP (source_passShape q) /\
      rootPhi=Level_substFn phi(source_blockLps (source_passShape q))(MAP LParam(source_blockLps (source_passShape q))) /\
      initial=source_consValues(MAP(\a. interp S cval normalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix baseRho))(source_ctxParams ctx))baseRho /\
      source_lfpFormerRecords S (source_flattenEnv base) priorval blocks /\
      ALL(\name. Env_find (source_flattenEnv base) name=NONE)(source_ctxNames ctx) /\
      GradedTransfer S cval normalEnv next genEnv /\
      GradedEnvModel S genEnv next /\
      source_callsSound S next genEnv phi(source_pureKnot mode anyFuel) /\
      ALL(\cv. cv_lparams cv=source_blockLps (source_passShape q) /\ source_closedWithParams(source_blockLps (source_passShape q))(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers q) /\
      ALL(source_resolved normalEnv)(source_ctxNames ctx) /\
      ALL(source_constsResolve normalEnv)(source_ctxParams ctx) /\
      source_posForestSupport normalEnv ctx forest /\
      source_bs_nP (source_passShape q)=LENGTH (source_ctxParams ctx) /\
      source_checkBlockClasses(source_pureKnot mode anyFuel)normalEnv (source_passShape q) (source_ctxParams ctx) (source_passCtors q)=INR(rd,(source_passClasses q)) /\
      LENGTH(source_genPrefix g)=LENGTH (source_ctxParams ctx)+(LENGTH(source_genSlots g)) /\
      GSat S cval normalEnv(source_variableContext (source_ctxParams ctx))phi(source_dropFrame (LENGTH(source_genSlots g))(source_consValues prefix baseRho)) /\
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
      LENGTH (APPEND(source_ctxParams ctx)hs)=source_hiAt ctx 0 /\
      source_posBoundCertifiedForest(source_pureKnot mode anyFuel)normalEnv ctx (source_passTable q) (APPEND(source_ctxParams ctx)hs) forest /\
      ALL(source_posLeafKey ctx)(source_posForest forest) /\
      rows=source_posAnnotateForest forest 1 0 /\
      source_lfpTableShape current /\
      source_lfpWidth current=source_lfpMembers current /\
      source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)=
    source_lfpFrame S current rootPhi initial(source_lfpCarrier S current rootPhi initial) /\
      GSat S cval normalEnv(source_variableContext (APPEND(source_ctxParams ctx)hs))phi(source_posReadback S cval normalEnv phi ctx[](LENGTH(source_genPrefix g)) (source_consValues prefix baseRho)) /\
      source_boundVariables (source_ctxParams ctx) /\
      source_memberNames (source_passShape q)=MAP cv_name (source_passFormers q) /\
      ALL(\cv. cv_lparams cv=source_blockLps (source_passShape q) /\ source_closedWithParams(source_blockLps (source_passShape q))(cv_type cv) /\
     ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers q) /\
      source_generationReady g /\
      ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
      source_ctxNumParams ctx<=(LENGTH(source_genPrefix g)) /\
      (APPEND(source_ctxParams ctx)hs)=APPEND(source_ctxParams ctx)hs /\
      forest=source_posAcceptedForest(source_pureKnot mode anyFuel)q ctx hs forests /\
      source_passParams q=source_ctxParams ctx /\
      genEnv=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
      source_lfpContainerReadingState S(source_flattenEnv base)priorval blocks /\
      source_lfpContainerSupportedState S genEnv next(APPEND blocks[current]) /\
      source_lfpShapeCoverage(APPEND blocks[current]) /\
      source_resultMapM(source_classFormerTy genEnv(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
      source_classRecTysOk(source_pureKnot mode anyFuel)genEnv g (source_blockK(source_passShape q))(source_bs_recs(source_passShape q))stream(source_readClasses rd)=INR gens /\
      source_boundVariables (APPEND(source_ctxParams ctx)hs) /\
      source_genNumParams g=source_bs_nP(source_passShape q) /\
      source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
      source_classesCtors(source_pureKnot mode anyFuel)genEnv(source_passShape q)(MAP cv_type(source_passFormers q))rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
      source_classRecsRulesOk(source_pureKnot mode anyFuel)genEnv (source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses rd)genEnv) g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR generated /\
      source_lfpCtorSyntaxCoverage genEnv(APPEND blocks[current]) /\
      source_lfpCtorReturnGuardCoverage genEnv(APPEND blocks[current]) /\
      source_lfpCtorResultCoverage genEnv(APPEND blocks[current]) /\
      ALL2(\cs ts. source_posInstDeriv(source_pureKnot mode anyFuel)normalEnv ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)hs cs)ts)(source_passCtors q)forests /\
      ALL(source_posPositiveContainerKey ctx)(source_posForest forest) /\
      source_lfpFullFitMono S current /\
      source_lfpLevel current rootPhi=Level_eval phi(source_ctxSort ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST[`priorval:kname->(kname->num)->V`,`cval:kname->(kname->num)->V`]
   (SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_BLOCK_GRAPH_INPUTS)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
   `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`baseRho:num->V`;`prefix:V list`] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  source_context_abbrev `normalEnv=source_flattenEnv(source_passEnv q)` THEN
  source_context_abbrev `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)` THEN
  source_context_abbrev `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  source_context_abbrev `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv` THEN
  source_context_abbrev `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  source_context_abbrev `rd=source_passReading q` THEN
  source_context_abbrev `rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))` THEN
  source_context_abbrev `initial=source_consValues(source_take(LENGTH(source_ctxParams ctx))prefix)baseRho` THEN
  source_anyfuel_actual_pass_static_trace "native-constructor-state" THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_containerHistoryInstalledState S genEnv next(APPEND blocks[current])`))) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerStaticState S next genEnv(APPEND blocks[current])`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks`))) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerStaticState S priorval(source_flattenEnv base)blocks`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  source_anyfuel_actual_pass_static_trace "accepted-former-run" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_CTOR_RUN
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `formerEnv:kenv` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p(source_blockRawRec p)=
    INR(normalEnv,source_passFormers q,source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "native-services" THEN
  SUBGOAL_THEN `!psi. source_callsSound S priorval(source_flattenEnv base)psi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN
    REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(REWRITE_RULE[GSYM(source_assumption
    `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`)]
   (source_anyfuel_actual_pass_static_native SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE)))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_containerAvailableHistoryState S cval normalEnv`))) THEN
  REWRITE_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_containerHistoryState S next genEnv`))) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_containerHistoryState S priorval(source_flattenEnv base)`))) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsSound S cval normalEnv phi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE THEN REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S next genEnv phi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  SUBGOAL_THEN `!k. source_callsSound S cval normalEnv phi(source_pureKnot mode k)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;`phi:kname->num`]
     SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[]];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "native-former-records" THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(REWRITE_RULE[
    GSYM(source_assumption `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`);
    GSYM(source_assumption `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`)]
   (source_anyfuel_actual_pass_static_native SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE)))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerFormerState S normalEnv cval(APPEND blocks[current])`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN
  source_anyfuel_actual_pass_static_trace "full-fit-monotonicity" THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(REWRITE_RULE[GSYM(source_assumption
    `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`)]
   (source_anyfuel_actual_pass_static_native SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FULL_FIT_MONO)))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_TAC] THEN
  source_anyfuel_actual_pass_static_trace "actual-constructor-transfer" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_NEST_PARAMS_RUN
   ["p",`source_passShape q`;"cvs",`source_passFormers q`;"find",`Env_find normalEnv`;"holes",`hs:kexpr list`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `first:constant_val`
   (X_CHOOSE_THEN `opened:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(REWRITE_RULE[
    GSYM(source_assumption `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`);
    GSYM(source_assumption `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs`);
    GSYM(source_assumption `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv`)]
   (source_anyfuel_actual_pass_static_native SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_CONSTRUCTORS_MODEL)))) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_retainedNames priorval(source_flattenEnv base)cval normalEnv` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption
     `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`;
     SOURCE_RECORDED_FORMER_READINGS])) THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACCEPTED_FORMERS_RETAINED
     ["cval",`priorval:kname->(kname->num)->V`;"env",`source_flattenEnv base`;"r",`source_pureKnot mode anyFuel`;
      "isRec",`source_blockRawRec p`;"out",`normalEnv:kenv`;"cvs",`source_passFormers q`;"p1",`source_passShape q`;
      "iws",`source_positiveIndexLevels`;"fields",`source_recordedFields ctx(source_passShape q)outs`;
      "results",`source_recordedResults ctx(source_passShape q)outs`]) THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersFresh normalEnv(MAP FST(source_allCtors(source_passShape q)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
     `source_blockRawRec p`;`source_passFormers q`;`source_pureKnot mode anyFuel`;
     `source_passCtors q`;`source_passSorts q`] THEN REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  SUBGOAL_THEN `genEnv=source_consSumCtors(source_bs_nP(source_passShape q))(source_allCtors(source_passShape q))normalEnv` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` ASSUME_TAC THENL
     [MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_CONTAINER_HISTORY_ACCEPTED_CTOR_ROWS_EXACT) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval normalEnv next genEnv` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs`;
     source_assumption `genEnv=source_consSumCtors(source_bs_nP(source_passShape q))(source_allCtors(source_passShape q))normalEnv`])) THEN
    MATCH_MP_TAC SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames priorval(source_flattenEnv base)next genEnv` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`normalEnv:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "actual-current-record" THEN
  SUBGOAL_THEN `source_lfpFormerRecord S current genEnv next /\ source_lfpConstructorDomains S current genEnv /\
    source_lfpCtorSyntax current genEnv /\ source_lfpCtorResults current genEnv` STRIP_ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerSupportedState S genEnv next(APPEND blocks[current])`))) THEN
    REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
     SOURCE_LFP_CONTAINER_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_CONSTRUCTOR_COVERAGE] THEN
    REWRITE_TAC[MEM_APPEND;MEM] THEN
    ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE;SOURCE_LFP_CTOR_RESULT_COVERAGE;MEM_APPEND;MEM];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "same-accepted-parameter-context" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_SEED_WITNESSES
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `seedCtx:source_nest_ctx`
   (X_CHOOSE_THEN `seedHoles:kexpr list`(X_CHOOSE_THEN `before:source_nest_state`
    (X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC))))] THEN
  SUBGOAL_THEN `seedCtx=ctx /\ seedHoles=hs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  UNDISCH_TAC `seedCtx=ctx` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `seedHoles=hs` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `source_genParams g=source_ctxParams ctx` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "concrete-root-inputs" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_ACTUAL_PASS_ROOT_INPUTS
   ["oldCalls",`source_pureKnot mode anyFuel`;"declarations",`ds:kdeclaration list`;"fe",`base:source_full_env`;
    "r",`source_pureKnot mode anyFuel`;"isRec",`source_blockRawRec p`;"holes",`hs:kexpr list`;
    "iws",`source_positiveIndexLevels`;"D",`current:source_lfp_datum`]) THEN
  (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`)])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[source_anyfuel_actual_pass_static_accept;
    (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`)])) THEN source_anyfuel_actual_pass_static_accept];STRIP_TAC] THEN
  source_anyfuel_actual_pass_static_trace "actual-accepted-forest" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_BLOCK_PASS_SUPPORTED_FOREST
   ["native",`cval:kname->(kname->num)->V`;"oldCalls",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;
    "isRec",`source_blockRawRec p`;"pass",`q:source_block_pass`;"env",`normalEnv:kenv`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `forestCtx:source_nest_ctx`(X_CHOOSE_THEN `forestHoles:kexpr list`
   (X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `forestCtx=ctx /\ forestHoles=hs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  UNDISCH_TAC `forestCtx=ctx` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `forestHoles=hs` THEN DISCH_THEN SUBST_ALL_TAC THEN
  source_context_abbrev `forest=source_posAcceptedForest(source_pureKnot mode anyFuel)q ctx hs forests` THEN
  source_context_abbrev `rows=source_posAnnotateForest forest 1 0` THEN
  SUBGOAL_THEN `ALL(source_posPositiveContainerKey ctx)(source_posForest forest)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_posForestSupport normalEnv ctx forest`))) THEN
    REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN SIMP_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "accepted-binding-and-table-bounds" THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_BINDING_INPUTS
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`;"holes",`hs:kexpr list`]) THEN
  (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`)])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_DECLARATION_SCOPE
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`]) THEN
  (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`)])) THEN
  ANTS_TAC THENL [CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_whnfFrames(source_pureKnot mode anyFuel)normalEnv` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`normalEnv:kenv`;
     `phi:kname->num`;`source_pureKnot mode anyFuel`]SOURCE_CALLS_WHNF_FRAMES) THEN
    source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_PASS_RANGE_TABLE
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`]) THEN
  (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`)])) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_TAC] THEN
  SUBGOAL_THEN `ALL(\nf. source_fvarRange(source_nfType nf)<=
    source_bs_nP(source_passShape q)+source_blockK(source_passShape q))(source_passTable q)` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(\nf. source_fvarRange(source_nfType nf)<=source_bs_nP(source_passShape q))(source_passTable q)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[LE_ADD;LE_TRANS];ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_PASS_CLASSES_OPENERS
   ["r",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;"isRec",`source_blockRawRec p`;
    "tys",`MAP cv_type(source_passFormers q)`;"ms",`source_genClasses g`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec Source_block_crest.SOURCE_BLOCK_CONTEXT_GEOMETRY
   ["p",`source_passShape q`;"cvs",`source_passFormers q`;"find",`Env_find normalEnv`]) THEN
  ANTS_TAC THENL [source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP(source_passShape q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CONTEXT_PARAMETER_COUNT THEN
    MAP_EVERY EXISTS_TAC[`source_passFormers q`;`Env_find normalEnv`;`hs:kexpr list`] THEN
    source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_BLOCK_NEST_PARAMETER_BOUNDS
   ["p",`source_passShape q`;"cvs",`source_passFormers q`;"find",`Env_find normalEnv`;"holes",`hs:kexpr list`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;
   (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `source_ctxNumParams ctx=source_bs_nP(source_passShape q)`)])) THEN DISCH_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> ASM_REWRITE_TAC[GSYM(source_assumption `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`);LE_ADD]));ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(source_ctxParams ctx)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLE_PREFIX THEN EXISTS_TAC `hs:kexpr list` THEN
    source_anyfuel_actual_pass_static_accept;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve normalEnv)(source_ctxParams ctx)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `ALL(source_constsResolve normalEnv)(APPEND(source_ctxParams ctx)hs)`))) THEN
    REWRITE_TAC[ALL_APPEND] THEN SIMP_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "accepted-member-metadata" THEN
  MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_BLOCK_INDS_NAMES) THEN
  ANTS_TAC THENL [source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  SUBGOAL_THEN `source_ctxLps ctx=source_blockLps(source_passShape q)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find normalEnv)=INR(ctx,hs)` THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CTXLPS];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersFresh(source_flattenEnv base)(source_passFormers q)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_ACCEPTED_FORMERS_FRESH) THEN
    ANTS_TAC THENL [CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\name. Env_find(source_flattenEnv base)name=NONE)(source_ctxNames ctx)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_formersFresh(source_flattenEnv base)(source_passFormers q)`))) THEN
    REWRITE_TAC[SOURCE_FORMERS_FRESH] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_ctxNames ctx=MAP cv_name(source_passFormers q)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ASM_REWRITE_TAC[ALL_MAP]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. cv_lparams cv=source_blockLps(source_passShape q) /\
    source_closedWithParams(source_blockLps(source_passShape q))(cv_type cv) /\
    ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers q)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))(source_passFormers q)` ASSUME_TAC THENL
     [MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_CHECKED_FORMERS_DECL_SCOPE) THEN
      ANTS_TAC THENL [source_anyfuel_actual_pass_static_accept;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `cv:constant_val` THEN DISCH_TAC THEN
    SUBGOAL_THEN `cv_lparams cv=source_ctxLps ctx` ASSUME_TAC THENL
     [MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_ACCEPTED_MEMBER_LEVELS) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];
      SUBGOAL_THEN `?j. source_nthOption(source_passFormers q)j=SOME cv`
       (X_CHOOSE_TAC `j:num`) THENL
       [ASM_MESON_TAC[MEM_EXISTS_EL;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
      MP_TAC(source_anyfuel_actual_pass_static_native SOURCE_ACCEPTED_CONTEXT_POSITION) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
      EXISTS_TAC `source_blockCapsAt(source_passShape q)j(source_blockRawRec p)` THEN
      SUBGOAL_THEN `source_getDefault(source_ctxNames ctx)j NAnon=cv_name cv` ASSUME_TAC THENL
       [SUBGOAL_THEN `source_ctxNames ctx=MAP cv_name(source_passFormers q)` SUBST1_TAC THENL
         [ASM_MESON_TAC[];ALL_TAC] THEN
        UNDISCH_TAC `source_nthOption(source_passFormers q)j=SOME cv` THEN
        REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[SOURCE_GET_DEFAULT;LENGTH_MAP;EL_MAP];ALL_TAC] THEN
      ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. cv_lparams cv=source_blockLps(source_passShape q) /\
    source_closedWithParams(source_blockLps(source_passShape q))(cv_type cv) /\
    ?caps. Env_find genEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers q)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `ALL(\cv. cv_lparams cv=source_blockLps(source_passShape q) /\
     source_closedWithParams(source_blockLps(source_passShape q))(cv_type cv) /\
     ?caps. Env_find normalEnv(cv_name cv)=SOME(CIIndAll cv caps))(source_passFormers q)`))) THEN
    (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_retainedNames cval normalEnv next genEnv`))) THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN
    MESON_TAC[distinctness "option"];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "retained-prior-records-and-companions" THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerSupportedState S(source_flattenEnv base)priorval blocks`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerReadingState S(source_flattenEnv base)priorval blocks`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_READING_STATE] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerFormerState S(source_flattenEnv base)priorval blocks`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv base`;`priorval:kname->(kname->num)->V`;
    `normalEnv:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`]
    SOURCE_LFP_PRIOR_RECORDS_AT_NEW_ROOTS_EXACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;STRIP_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpContainerStaticState S cval normalEnv blocks`))) THEN
  REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posExpansionScope normalEnv blocks(source_ctxNames ctx)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `source_ctxNames ctx=source_memberNames(source_passShape q)`])) THEN
    MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACCEPTED_FORMERS_EXPANSION_SCOPE
     ["r",`source_pureKnot mode anyFuel`;"prior",`source_flattenEnv base`;"isRec",`source_blockRawRec p`;
      "env",`normalEnv:kenv`;"cvs",`source_passFormers q`;"p1",`source_passShape q`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "concrete-current-datum-metadata" THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(REWRITE_RULE[GSYM(source_assumption
    `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`)]
   (source_anyfuel_actual_root_hpred_spec SOURCE_RECORDED_LFP_RAW
    ["cval",`priorval:kname->(kname->num)->V`;"env",`source_flattenEnv base`;
     "iws",`source_positiveIndexLevels`;"p",`source_passShape q`])))) THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpLparams current=source_ctxLps ctx` ASSUME_TAC THENL
   [EXPAND_TAC "current" THEN REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LPARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues current)(source_lfpFrozenEnv current)cval normalEnv` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpTableShape current` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpShapeCoverage(APPEND blocks[current])`))) THEN
    REWRITE_TAC[SOURCE_LFP_SHAPE_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams current)=LENGTH(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ACTUAL_PASS_PARAMETER_SHAPE
     ["fe",`base:source_full_env`;"r",`source_pureKnot mode anyFuel`;"isRec",`source_blockRawRec p`;
      "holes",`hs:kexpr list`;"iws",`source_positiveIndexLevels`]) THEN
    (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`);
     GSYM(source_assumption `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`)])) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_static_accept;
     DISCH_THEN(MP_TAC o AP_TERM `LENGTH:kexpr list->num`) THEN
     REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames current)0=SOME(cv_name first)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_lfpNames current=MAP cv_name(source_passFormers q)` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP]];ALL_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpFormerRecord S current genEnv next`))) THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(SPECL[`0`;`cv_name first`](REWRITE_RULE[SOURCE_LFP_FORMER_SYNTAX]
   (source_assumption `source_lfpFormerSyntax current genEnv`))))) THEN
  ANTS_TAC THENL [source_anyfuel_actual_pass_static_accept;
   DISCH_THEN(X_CHOOSE_THEN `entry:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC))] THEN
  SUBGOAL_THEN `cv_lparams entry=source_lfpLparams current` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`genEnv:kenv`;`0`;`cv_name first`;`caps:ind_caps`] THEN
    REPEAT CONJ_TAC THEN TRY source_anyfuel_actual_pass_static_accept THEN
    (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpFormerEntry current genEnv 0(cv_name first)entry caps`))) THEN
    REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nameNodup(source_lfpLparams current)` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_lfpFormerEntry current genEnv 0(cv_name first)entry caps`))) THEN
    (source_context_tactic(fun source_assumption -> REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY;GSYM(source_assumption `cv_lparams entry=source_lfpLparams current`)])) THEN
    MESON_TAC[];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "exact-final-static-normalization" THEN
  SUBGOAL_THEN `initial=source_consValues(MAP(\a. interp S cval normalEnv
    (source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix baseRho))(source_ctxParams ctx))baseRho` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `initial=source_consValues(MAP(\a. interp S cval normalEnv
     (source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix baseRho))(source_ctxParams ctx))
     (source_dropFrame(LENGTH(source_genPrefix g))(source_consValues prefix baseRho))`))) THEN
    (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)`);SOURCE_DROP_FRAME_CONS])) THEN
    DISCH_THEN ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_bs_nP(source_passShape q)=LENGTH(source_ctxParams ctx) /\
    LENGTH(source_lfpParams current)=source_bs_nP(source_passShape q) /\
    source_memberNames(source_passShape q)=MAP cv_name(source_passFormers q) /\
    source_lfpLparams current=source_blockLps(source_passShape q) /\
    rootPhi=Level_substFn phi(source_lfpLparams current)(MAP LParam(source_lfpLparams current)) /\
    rootPhi=Level_substFn phi(source_blockLps(source_passShape q))(MAP LParam(source_blockLps(source_passShape q)))`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`;
       source_assumption `source_ctxNumParams ctx=source_bs_nP(source_passShape q)`]));
      (source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `LENGTH(source_lfpParams current)=LENGTH(source_ctxParams ctx)`;
       source_assumption `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`;
       source_assumption `source_ctxNumParams ctx=source_bs_nP(source_passShape q)`]));
      CONV_TAC SYM_CONV THEN source_anyfuel_actual_pass_static_accept;
      (source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `source_lfpLparams current=source_ctxLps ctx`;
       source_assumption `source_ctxLps ctx=source_blockLps(source_passShape q)`]));
      (source_context_tactic(fun source_assumption -> REWRITE_TAC[source_assumption `source_lfpLparams current=source_ctxLps ctx`])) THEN source_anyfuel_actual_pass_static_accept;
      (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `source_ctxLps ctx=source_blockLps(source_passShape q)`)])) THEN
       source_anyfuel_actual_pass_static_accept];ALL_TAC] THEN
  source_anyfuel_actual_pass_static_trace "all-one-hundred-static-inputs" THEN
  EXISTS_TAC `forests:(source_pos_tree list)list` THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  (source_context_tactic(fun source_assumption -> (fun goal ->
   let norm=[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`);
      GSYM(source_assumption `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`);
      GSYM(source_assumption `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs`);
      GSYM(source_assumption `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv`);
      GSYM(source_assumption `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs`);
      GSYM(source_assumption `rd=source_passReading q`);
      GSYM(source_assumption `rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx))`);
      GSYM(source_assumption `initial=source_consValues(source_take(LENGTH(source_ctxParams ctx))prefix)baseRho`);
      GSYM(source_assumption `forest=source_posAcceptedForest(source_pureKnot mode anyFuel)q ctx hs forests`);
      GSYM(source_assumption `rows=source_posAnnotateForest forest 1 0`)] in
   (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN REWRITE_TAC norm THEN
    REPEAT CONJ_TAC THEN FIRST[REFL_TAC;FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;source_anyfuel_actual_pass_static_accept])goal))));;
let source_anyfuel_fitted_actual_pass_graph_inputs_exact_theorems=[
 "SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT",SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL ACTUAL PASS STATIC INPUTS EXACT VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_pass_graph_inputs_exact_theorems;;
