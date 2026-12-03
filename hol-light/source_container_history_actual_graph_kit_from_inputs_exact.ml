(* Separate source repair: derive reverse abbreviation equations; every
   explicit premise access uses an actual local theorem, never bare ASSUME.
   Original statements are unchanged. Uncompiled and unsealed. *)
(* Source-only same-witness GraphRecKit assembly routed through the concrete
   accepted-pass static extraction. No kernel acceptance is claimed. *)
(* Source-only separately named derivative. The original archived draft is
   unchanged. Its final assembly uses an explicit five-clause equivalence
   with universe/application normalization; no new premise is added. *)
(* Direct native graph kit. The actual pass/genRecCheck produces
   the exact native state and generator witnesses; the checked four laws
   combine with source-extracted induction at each typed fitted prefix. *)
open Con_leche;;
open Source_context_exact;;
open Set_model_graphrec;;
open Source_fitted_graph_contract;;
open Source_fitted_graph_kit_clauses;;
open Source_fitted_actual_pass_graph_induction_from_inputs_exact;;
open Source_container_history_graph_laws;;
let source_actual_graph_kit_clauses_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT = prove
 (`!S priorval ds pins base p mode q blocks nested block generated.
   source_genRecCheck(source_core mode)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR generated /\
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)priorval blocks /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) ==>
   ?ctx hs outs st g stream gens.
    (source_blockRawRec p <=> source_blockRawRec(source_passShape q)) /\
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestUniform ctx(source_passCtors q)=INR T /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    source_checkAbsCtorSortsAll(source_core mode)(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)outs=INR T /\
    source_passKinds q=MAP(MAP FST)outs /\ source_passNormals q=MAP(MAP SND)outs /\
    source_containerHistoryInstalledState S
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_recordedCtorReadings S priorval(source_flattenEnv base)
      (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_classesNfs (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passTable q)
     (source_passClasses q)=INR(source_genClasses g) /\
    source_classesCtors (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)(MAP cv_type(source_passFormers q))(source_passReading q)
     (source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
    source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
    source_classRecTysOk (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    source_classRecsRulesOk (source_core mode) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_classFeR(source_passShape q)(source_genClasses g)gens
      (source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))g
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR generated
    /\ (!phi baseRho prefix.
      let cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
      let next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs in
      let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
      let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs in
      let rd=source_passReading q in
      source_goodFields S next genEnv phi baseRho(source_readFields 0(source_genPrefix g)) /\
      source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
      source_fittedGraphKit S next genEnv(APPEND blocks[current])phi baseRho g rd prefix)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))))))) THEN
  FIRST_X_ASSUM(fun th ->
   if List.map(fun v->fst(dest_var v))(fst(strip_forall(concl th)))=["phi";"baseRho";"prefix"]
   then LABEL_TAC "executed_induction" th else failwith "Expected executed prefix induction") THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
   `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`baseRho:num->V`;`prefix:V list`] THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  source_context_abbrev `normalEnv=source_flattenEnv(source_passEnv q)` THEN
  source_context_abbrev `cval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)` THEN
  source_context_abbrev `next=source_recordedCtorReadings S priorval(source_flattenEnv base)cval normalEnv ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  source_context_abbrev `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv` THEN
  source_context_abbrev `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  source_context_abbrev `rd=source_passReading q` THEN
  USE_THEN "executed_induction"(MP_TAC o SPECL[`phi:kname->num`;`baseRho:num->V`;`prefix:V list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  MP_TAC(source_actual_graph_kit_clauses_spec SOURCE_CONTAINER_HISTORY_GRAPH_RECURSOR_LAWS
   ["priorBlocks",`blocks:source_lfp_datum list`;"cval",`next:kname->(kname->num)->V`;
    "env",`genEnv:kenv`;"blocks",`APPEND(blocks:source_lfp_datum list)[current]`;
    "fe",`base:source_full_env`;"isRec",`source_blockRawRec p`;
    "tys",`MAP cv_type(source_passFormers q)`;"rho",`baseRho:num->V`;
    "holes",`hs:kexpr list`;"iws",`source_positiveIndexLevels`;
    "recK",`source_blockK(source_passShape q)`;
    "envR",`source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses rd)genEnv`;
    "rules",`generated:(constant_val#source_target_major#kexpr list)list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  REWRITE_TAC[SOURCE_FITTED_GRAPH_KIT_CLAUSES;LET_DEF;LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_history_actual_graph_kit_from_inputs_exact_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT",SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY ACTUAL GRAPH KIT CLAUSES VERIFIED] %s\n%!" name)source_container_history_actual_graph_kit_from_inputs_exact_theorems;;
