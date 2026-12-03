(* Source-only arbitrary-fuel recursor/table connection. All original
   statements are preserved. The exact recorded values/environments are
   substituted literally, avoiding abbreviation-orientation assumptions.
   Actual local assumptions are selected from the tactic context. No new
   callback/common-fuel premise; uncompiled/unsealed. *)
(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_accepted_candidate;;
open Source_anyfuel_container_history_actual_graph_kit_from_inputs_exact;;
open Source_anyfuel_container_history_generated_installed_exact;;
open Source_anyfuel_container_history_pass_checking_transfer_exact;;
open Source_anyfuel_prefix;;
open Source_basis_grading;;
open Source_container_history_installed_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_declaration_checks;;
open Source_eta_names_block;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;

let source_anyfuel_actual_recursor_state_literal_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL = prove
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
      source_goodFields S next genEnv phi baseRho(source_readFields 0(source_genPrefix g)) /\
      source_spineFit S next genEnv phi baseRho(source_readFields 0(source_genPrefix g))prefix ==>
      source_fittedGraphKit S next genEnv(APPEND blocks[current])phi baseRho g rd prefix)
    /\ (let normalEnv=source_flattenEnv(source_passEnv q) in
        let normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs(source_passFormers q) in
        let next=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
          ctx source_positiveIndexLevels(source_passShape q)outs in
        let genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv in
        let current=source_recordedLfpData S priorval(source_flattenEnv base)ctx
          source_positiveIndexLevels(source_passShape q)outs in
        let finalEnv=source_consBlockRecsT(Env_find genEnv)(source_passShape q)0 generated genEnv in
        let finalval=source_graphRecReadings S next genEnv(APPEND blocks[current])g(source_passReading q)generated in
        source_containerHistoryInstalledState S finalEnv finalval(APPEND blocks[current]) /\
        source_containerAvailableHistoryState S normalval normalEnv /\
        GradedTransfer S normalval normalEnv finalval finalEnv /\
        source_retainedNames next genEnv finalval finalEnv /\ MEM current(APPEND blocks[current]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))))))) THEN
  FIRST_X_ASSUM(fun th ->
   if List.map(fun v->fst(dest_var v))(fst(strip_forall(concl th)))=["phi";"baseRho";"prefix"]
   then LABEL_TAC "actual_prefix_kit" th else failwith "Expected actual fitted prefix kit") THEN
  SUBGOAL_THEN `source_lfpContainerReadingState S(source_flattenEnv base)priorval blocks /\
    source_lfpShapeCoverage blocks` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_SUPPORTED_STATE;
      SOURCE_LFP_CONTAINER_STATIC_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames (source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES] THEN
    MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;
      `source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
      `source_blockRawRec p`;`before:kenv`;`source_passFormers q`;`source_passShape q`;
      `ctx:source_nest_ctx`;`hs:kexpr list`]SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `!phi prefix.
    source_goodFields S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
    source_spineFit S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))) phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
    source_fittedGraphKit S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)])phi(\i. st_empty S)g(source_passReading q)prefix`
    ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`phi:kname->num`;`prefix:V list`] THEN STRIP_TAC THEN
    USE_THEN "actual_prefix_kit"(MP_TAC o SPECL[`phi:kname->num`;`\i:num. st_empty S`;`prefix:V list`]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(source_anyfuel_actual_recursor_state_literal_spec SOURCE_ANYFUEL_CONTAINER_GENERATED_INSTALLED_STATE_EXACT
   ["current",`source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs`;"anyFuel",`anyFuel:num`;"priorBlocks",`blocks:source_lfp_datum list`;"cval",`(source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs):kname->(kname->num)->V`;
    "env",`(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))):kenv`;"blocks",`APPEND(blocks:source_lfp_datum list)[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)]`;
    "fe",`base:source_full_env`;"isRec",`source_blockRawRec p`;
    "tys",`MAP cv_type(source_passFormers q)`;"np",`source_bs_nP(source_passShape q)`;
    "incoming",`stream:constant_val list`;"rows",`generated:(constant_val#source_target_major#kexpr list)list`;
    "recOf",`source_classRecOf(source_readClasses(source_passReading q))gens`;
    "envR",`source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`;
    "find",`Env_find (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))`;"history",`ds:kdeclaration list`;
    "hcalls",`source_pureKnot mode anyFuel`;"hpins",`pins:nat_pin_set list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_PASS_CHECKING_TRANSFER_EXACT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    (source_graphRecReadings S (source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs) (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[(source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs)])g(source_passReading q)generated)
    (source_consBlockRecsT(Env_find (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))(source_passShape q)0 generated (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`(source_recordedCtorReadings S priorval(source_flattenEnv base)(source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)) (source_flattenEnv(source_passEnv q))
    ctx source_positiveIndexLevels(source_passShape q)outs):kname->(kname->num)->V`;`(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))):kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MEM_APPEND;MEM]);;
let source_anyfuel_container_history_actual_recursor_state_literal_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_actual_recursor_state_literal_theorems;;
