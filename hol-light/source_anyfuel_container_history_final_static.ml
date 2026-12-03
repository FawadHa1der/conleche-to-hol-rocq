(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_history_graph_ready;;
open Source_anyfuel_prefix;;
open Source_container_history_static_bridge;;
open Source_container_lfp_state;;
open Source_former_fold;;
open Source_graph_rec_assignment;;
open Source_history_static_fold;;
open Source_rec_names_accepted;;
open Source_rec_scope;;
open Source_resolution_lookup_growth;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_STATIC_STATE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np incoming gens rows recOf envR nested block find.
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
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) ==>
   source_historyStaticState S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env) /\
   GradedTransfer S cval env(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY)))SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`S:st_ops`;`env:kenv`;
    `cval:kname->(kname->num)->V`;`source_graphRecAssignment S cval env blocks g(source_passReading q)`;
    `0`;`find:kname->constant_info option`;`source_passShape q`]SOURCE_HISTORY_STATIC_RECS_FOLD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_STATIC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SOURCE_FORMERS_FRESH;GSYM MAP_o;o_DEF;ALL_MAP] THEN CONJ_TAC THENL
       [MP_TAC(MATCH_MP SOURCE_GEN_REC_NAMES_NODUP(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[];
        MP_TAC(MATCH_MP SOURCE_GEN_REC_FRESH(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[]];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALL_MAP;o_DEF] THEN MP_TAC(MATCH_MP SOURCE_GEN_REC_TYPES_SCOPED(ASSUME `source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested(source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[]];
    REWRITE_TAC[GSYM SOURCE_GRAPH_REC_READINGS]]);;
let source_anyfuel_container_history_final_static_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_STATIC_STATE",SOURCE_ANYFUEL_CONTAINER_HISTORY_FINAL_STATIC_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_final_static_theorems;;
