(* Separate source repair: derive reverse abbreviation equations; every
   explicit premise access uses an actual local theorem, never bare ASSUME.
   Original fixed-core and arbitrary-fuel drafts remain unchanged.
   This separate arbitrary-fuel source is uncompiled and unsealed. *)
(* Source-only same-witness fifth law, consuming the concrete accepted-pass
   extraction. The HOL statement is byte-identical to the preserved endpoint;
   neither the extraction nor this composition is yet kernel checked. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_context_exact;;
open Source_anyfuel_fitted_actual_root_hpredecessor;;
open Source_anyfuel_fitted_actual_graph_induction;;
open Source_anyfuel_fitted_actual_pass_graph_inputs_exact;;
let source_anyfuel_actual_pass_graph_accept = FIRST_ASSUM ACCEPT_TAC;;
let SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT = prove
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
      let cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
      let next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs in
      let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
      let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs in
      let rd=source_passReading q in
      source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
      !P. (!x. st_mem S x(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) /\
    (?d. source_classDecoded S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd) x d /\
     !u. st_mem S u(source_fittedClassPredecessors S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)(source_generatedCall S next genEnv phi(source_classPoint S(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassMember(APPEND blocks[current])g rd))baseRho(source_callData g rd)prefix) d) ==> P u) ==> P x) ==>
    !x. st_mem S x(source_fittedClassUnion S (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)(source_storedClassParams S next genEnv phi baseRho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) ==> P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN source_anyfuel_actual_pass_graph_accept;ALL_TAC] THEN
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
  FIRST_X_ASSUM(MP_TAC o SPECL[`phi:kname->num`;`baseRho:num->V`;`prefix:V list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  (source_context_tactic(fun source_assumption -> REWRITE_TAC[GSYM(source_assumption `normalEnv=source_flattenEnv(source_passEnv q)`);
    GSYM(source_assumption `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`);
    GSYM(source_assumption `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs`);
    GSYM(source_assumption `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv`)])) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC) THEN
  source_context_abbrev `forest=source_posAcceptedForest(source_pureKnot mode anyFuel)q ctx hs forests` THEN
  source_context_abbrev `rows=source_posAnnotateForest forest 1 0` THEN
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
  MP_TAC(source_anyfuel_actual_root_hpred_spec SOURCE_ANYFUEL_FITTED_ACTUAL_GRAPH_INDUCTION
   ["declarations",`ds:kdeclaration list`;"oldCalls",`source_pureKnot mode anyFuel`;"fe",`base:source_full_env`;
    "inputShape",`p:source_block_shape`;"isRec",`source_blockRawRec p`;"pass",`q:source_block_pass`;
    "native",`cval:kname->(kname->num)->V`;"holes",`hs:kexpr list`;
    "base",`APPEND(source_ctxParams ctx)(hs:kexpr list)`;"initialBase",`baseRho:num->V`;
    "delta",`LENGTH(source_genSlots g)`;"np",`source_bs_nP(source_passShape q)`;
    "recK",`source_blockK(source_passShape q)`;"iws",`source_positiveIndexLevels`;
    "envR",`source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses rd)genEnv`;
    "rules",`generated:(constant_val#source_target_major#kexpr list)list`]) THEN
   REWRITE_TAC norm THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST[REFL_TAC;FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;source_anyfuel_actual_pass_graph_accept];
     DISCH_THEN ACCEPT_TAC])goal))));;
let source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact_theorems=[
 "SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT",SOURCE_ANYFUEL_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL ACTUAL PASS FIFTH LAW FROM INPUTS EXACT VERIFIED] %s\n%!" name)source_anyfuel_fitted_actual_pass_graph_induction_from_inputs_exact_theorems;;
