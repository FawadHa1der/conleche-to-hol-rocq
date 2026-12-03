(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* Source-only separately named composition through the explicit graph-kit
   clauses adapter. Original archived source and every HOL statement remain
   unchanged; only OCaml provider/theorem bindings and export labels differ.
   This file has not been compiled or executed. *)
(* Actual generation and its derived graph kit construct the full pretable
   native state. The same witnesses expose the temporary available checker
   state and its transfer, so table installation needs no semantic callback. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_actual_graph_kit_from_inputs_exact;;
open Source_container_history_generated_installed;;
open Source_container_history_pass_checking_transfer;;
open Source_container_history_installed_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_recorded_lfp_data;;
open Source_stored_lfp_data;;
open Source_accepted_candidate;;
open Source_eta_names_block;;
open Source_declaration_checks;;
open Source_basis_grading;;
let source_actual_recursor_state_clauses_spec th bindings =
 ISPECL(List.map(fun v->try List.assoc(fst(dest_var v))bindings with Not_found->v)
  (fst(strip_forall(concl th))))th;;
let SOURCE_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_CHECKED_CONTEXT = prove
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
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACTUAL_GRAPH_KIT_FROM_INPUTS_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
   (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state`
    (X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
     (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))))))) THEN
  FIRST_X_ASSUM(fun th ->
   if List.map(fun v->fst(dest_var v))(fst(strip_forall(concl th)))=["phi";"baseRho";"prefix"]
   then LABEL_TAC "actual_prefix_kit" th else failwith "Expected actual fitted prefix kit") THEN
  source_context_abbrev `normalEnv=source_flattenEnv(source_passEnv q)` THEN
  source_context_abbrev `normalval=source_recordedFormerReadings S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)` THEN
  source_context_abbrev `next=source_recordedCtorReadings S priorval(source_flattenEnv base)normalval normalEnv
    ctx source_positiveIndexLevels(source_passShape q)outs` THEN
  source_context_abbrev `genEnv=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)normalEnv` THEN
  source_context_abbrev `current=source_recordedLfpData S priorval(source_flattenEnv base)ctx
    source_positiveIndexLevels(source_passShape q)outs` THEN
  SUBGOAL_THEN `source_lfpContainerReadingState S(source_flattenEnv base)priorval blocks /\
    source_lfpShapeCoverage blocks` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_SUPPORTED_STATE;
      SOURCE_LFP_CONTAINER_STATIC_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNames current=source_memberNames(source_passShape q)` ASSUME_TAC THENL
   [EXPAND_TAC "current" THEN REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES] THEN
    MP_TAC(SPECL[`source_core mode`;`base:source_full_env`;`p:source_block_shape`;
      `source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_CTOR_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL[`source_core mode`;`source_flattenEnv base`;`p:source_block_shape`;
      `source_blockRawRec p`;`before:kenv`;`source_passFormers q`;`source_passShape q`;
      `ctx:source_nest_ctx`;`hs:kexpr list`]SOURCE_ACCEPTED_CONTEXT_LAYOUT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `!phi prefix.
    source_goodFields S next genEnv phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
    source_spineFit S next genEnv phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
    source_fittedGraphKit S next genEnv(APPEND blocks[current])phi(\i. st_empty S)g(source_passReading q)prefix`
    ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`phi:kname->num`;`prefix:V list`] THEN STRIP_TAC THEN
    USE_THEN "actual_prefix_kit"(MP_TAC o SPECL[`phi:kname->num`;`\i:num. st_empty S`;`prefix:V list`]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(source_actual_recursor_state_clauses_spec SOURCE_CONTAINER_GENERATED_INSTALLED_STATE
   ["priorBlocks",`blocks:source_lfp_datum list`;"cval",`next:kname->(kname->num)->V`;
    "env",`genEnv:kenv`;"blocks",`APPEND(blocks:source_lfp_datum list)[current]`;
    "fe",`base:source_full_env`;"isRec",`source_blockRawRec p`;
    "tys",`MAP cv_type(source_passFormers q)`;"np",`source_bs_nP(source_passShape q)`;
    "incoming",`stream:constant_val list`;"rows",`generated:(constant_val#source_target_major#kexpr list)list`;
    "recOf",`source_classRecOf(source_readClasses(source_passReading q))gens`;
    "envR",`source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))genEnv`;
    "find",`Env_find genEnv`;"history",`ds:kdeclaration list`;
    "hcalls",`source_core mode`;"hpins",`pins:nat_pin_set list`]) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_PASS_CHECKING_TRANSFER) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S normalval normalEnv
    (source_graphRecReadings S next genEnv(APPEND blocks[current])g(source_passReading q)generated)
    (source_consBlockRecsT(Env_find genEnv)(source_passShape q)0 generated genEnv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`next:kname->(kname->num)->V`;`genEnv:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;MEM_APPEND;MEM]);;
let source_container_history_actual_recursor_state_checked_context_theorems=[
 "SOURCE_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_CHECKED_CONTEXT",SOURCE_CONTAINER_HISTORY_ACTUAL_RECURSOR_STATE_CHECKED_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL RECURSOR STATE CLAUSES VERIFIED] %s\n%!" name)source_container_history_actual_recursor_state_checked_context_theorems;;
