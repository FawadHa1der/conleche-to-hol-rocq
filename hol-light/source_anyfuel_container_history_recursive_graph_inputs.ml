(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_container_history_complete_block_pass_state;;
open Source_anyfuel_container_history_recursive_formers;;
open Source_anyfuel_prefix;;
open Source_block_pass_positivity;;
open Source_container_history_complete_block_pass_state;;
open Source_container_history_installed_state;;
open Source_container_history_recursive_formers;;
open Source_container_history_recursive_graph_inputs;;
open Source_container_history_state;;
open Source_container_static_state;;
open Source_eta_names_block;;
open Source_exact_generation_inputs;;
open Source_positivity_frames;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_BLOCK_GRAPH_INPUTS = prove
 (`!S cval ds pins base p mode anyFuel q blocks nested block generated.
   source_genRecCheck(source_pureKnot mode anyFuel)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR generated /\
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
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
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpCtorValueCoverage S(source_recordedCtorReadings S cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))(source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
    source_lfpPositiveIndexCoverage(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\ source_lfpInjectionCoverage S(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs]) /\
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
      (source_classRecOf(source_readClasses(source_passReading q))gens)gens(source_readClasses(source_passReading q))=INR generated`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_COMPLETE_BLOCK_PASS_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_lfpContainerStaticState S
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx source_positiveIndexLevels(source_passShape q)outs)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs])`
    MP_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE];
     REWRITE_TAC[SOURCE_LFP_CONTAINER_STATIC_STATE] THEN STRIP_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(source_blockRawRec p <=> source_blockRawRec(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`source_blockRawRec p`;
      `before:kenv`;`source_passFormers q`;`source_passShape q`]SOURCE_ACCEPTED_RAW_REC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_containerHistoryState S cval(source_flattenEnv base) /\ source_envScoped(source_flattenEnv base)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;
    `base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`source_flattenEnv(source_passEnv q)`;
    `source_passFormers q`;`source_passShape q`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `source_passCtors q`;`source_passSorts q`;`mode:source_mode`;`anyFuel:num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`source_positiveIndexLevels`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `source_whnfFrames(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`S:st_ops`;
     `source_recordedFormerReadings S cval(source_flattenEnv base)ctx source_positiveIndexLevels(source_passShape q)outs(source_passFormers q)`;
     `source_flattenEnv(source_passEnv q)`;`\n:kname. 0`;`source_pureKnot mode anyFuel`]SOURCE_CALLS_WHNF_FRAMES) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`base:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`;
    `source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`;`nested:bool`;`block:constant_info list`;`generated:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_EXACT_INPUTS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;
    `st:source_nest_state`;`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_recursive_graph_inputs_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_BLOCK_GRAPH_INPUTS",SOURCE_ANYFUEL_CONTAINER_HISTORY_RECURSIVE_BLOCK_GRAPH_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_graph_inputs_theorems;;
