(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_history_graph_ready;;
open Source_anyfuel_prefix;;
open Source_container_history_class_fer;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_former_fold;;
open Source_graph_rec_assignment;;
open Source_rec_callee_position;;
open Source_rec_names_accepted;;
open Source_rec_scope;;
open Source_rec_value_lookup;;
open Source_resolution_lookup_growth;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_BARE_GRAPH_STATE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np incoming gens rows recOf envR nested block.
   SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q)) /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) ==>
   source_containerHistoryState S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_RULES_FULL_DECLARATIONS THEN
    MAP_EVERY EXISTS_TAC[`source_readClasses(source_passReading q)`;`source_pureKnot mode anyFuel`;`env:kenv`;`envR:kenv`;
      `g:source_class_gen`;`recOf:num->kname option`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersReady S env cval(source_graphRecAssignment S cval env blocks g(source_passReading q))0 gens`
    ASSUME_TAC THENL
   [MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY)))SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\cv. source_closedWithParams(cv_lparams cv)(cv_type cv))gens` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_bs_recs(source_passShape q)`;`source_pureKnot mode anyFuel`;`env:kenv`;`g:source_class_gen`;
     `source_blockK(source_passShape q)`;`incoming:constant_val list`;`source_readClasses(source_passReading q)`;
     `gens:constant_val list`]SOURCE_CLASS_REC_TYPES_SCOPED) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersFresh env gens` ASSUME_TAC THENL
   [UNDISCH_TAC `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SOURCE_FORMERS_FRESH;GSYM MAP_o;o_DEF;ALL_MAP] THEN CONJ_TAC THENL
     [MP_TAC(MATCH_MP SOURCE_GEN_REC_NAMES_NODUP(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN ASM_REWRITE_TAC[];
      MP_TAC(MATCH_MP SOURCE_GEN_REC_FRESH(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  UNDISCH_TAC `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[SOURCE_GRAPH_REC_READINGS;SOURCE_REC_READINGS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_CLASS_FER THEN
  MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`incoming:constant_val list`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_graph_state_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_BARE_GRAPH_STATE",SOURCE_ANYFUEL_CONTAINER_HISTORY_BARE_GRAPH_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_graph_state_theorems;;
