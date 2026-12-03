(* The complete generated recursor store retains native data and exposes
   both semantic transport and exact old readings for the table phase.
   Its graph kit is the same concrete generated kit used by the model. *)
open Con_leche;;
open Source_container_history_installed_state;;
open Source_container_installed_history_state;;
open Source_container_history_final_static;;
open Source_container_history_final_companions;;
open Source_container_static_state;;
open Source_graph_rec_assignment;;
open Source_rec_names_accepted;;
open Source_former_values;;
open Source_former_fold;;
open Source_resolution_lookup_growth;;
let SOURCE_CONTAINER_GENERATED_INSTALLED_STATE = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find history hcalls hpins.
   let rd=source_passReading q in let shape=source_passShape q in
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
   source_verifiedChecks mode /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\
   source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_generationReady g /\
   source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) /\
   source_classesCtors(source_core mode)env shape tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   find=Env_find env /\
   np=source_bs_nP shape /\
   recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\
   source_genParams g=source_passParams q ==>
   source_containerHistoryInstalledState S(source_consBlockRecsT find shape 0 rows env)
    (source_graphRecReadings S cval env blocks g rd rows)blocks /\
   GradedTransfer S cval env(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find shape 0 rows env) /\
   source_retainedNames cval env(source_graphRecReadings S cval env blocks g rd rows)
    (source_consBlockRecsT find shape 0 rows env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_LFP_CONTAINER_STATIC_STATE]
    (ASSUME `source_containerHistoryInstalledState S env cval blocks`)) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_INSTALLED_HISTORY_STATE)))
    SOURCE_CONTAINER_INSTALLED_HISTORY_STATE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_HISTORY_FINAL_STATIC_STATE)))
    SOURCE_CONTAINER_HISTORY_FINAL_STATIC_STATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_formersFresh env(MAP FST(rows:(constant_val#source_target_major#kexpr list)list))`
    ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FORMERS_FRESH;GSYM MAP_o;o_DEF;ALL_MAP] THEN CONJ_TAC THENL
     [MP_TAC(MATCH_MP SOURCE_GEN_REC_NAMES_NODUP(ASSUME
       `source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
        (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[];
      MP_TAC(MATCH_MP SOURCE_GEN_REC_FRESH(ASSUME
       `source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
        (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows`)) THEN REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpContainerStaticState S cval env blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `blocks:source_lfp_datum list`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `find:kname->constant_info option`;`source_passShape q`;`0`;
    `source_graphRecAssignment S cval env blocks g(source_passReading q)`]
    SOURCE_CONTAINER_RECS_INSTALLED_COMPANIONS) THEN
  REWRITE_TAC[GSYM SOURCE_GRAPH_REC_READINGS] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE]);;
let source_container_history_generated_installed_theorems=[
 "SOURCE_CONTAINER_GENERATED_INSTALLED_STATE",SOURCE_CONTAINER_GENERATED_INSTALLED_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED INSTALLED STATE VERIFIED] %s\n%!" name)source_container_history_generated_installed_theorems;;
