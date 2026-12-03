(* Every generated RHS is graded in the final rule-bearing graph model. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_rec_callee_position;;
open Source_rec_store_view;;

open Source_container_history_state;;
open Source_container_history_bare_rules;;
open Source_final_rule_grading;;
open Spine_model;;
let SOURCE_CONTAINER_HISTORY_FINAL_RULES_GRADED = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np incoming gens rows recOf envR nested block find.
   SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   envR=source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env /\
   LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q)) /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) ==>
   !phi. ALL(\row. ALL(\rhs. !rho. GradedDenoted S
     (source_graphRecReadings S cval env blocks g(source_passReading q)rows)
     (source_consBlockRecsT find(source_passShape q)0 rows env)rhs phi rho)(SND(SND row)))rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECS_RULES_FULL_DECLARATIONS THEN
    MAP_EVERY EXISTS_TAC[`source_readClasses(source_passReading q)`;`source_core mode`;`env:kenv`;`envR:kenv`;
      `g:source_class_gen`;`recOf:num->kname option`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RULE_ROWS_VIEW_GRADED THEN EXISTS_TAC `envR:kenv` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLASS_FER_FINAL_VIEW THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_HISTORY_BARE_RULES_GRADED)))SOURCE_CONTAINER_HISTORY_BARE_RULES_GRADED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(MP_TAC o SPEC `phi:kname->num`) THEN DISCH_THEN MATCH_ACCEPT_TAC]]);;
let source_container_history_final_rules_theorems=["SOURCE_CONTAINER_HISTORY_FINAL_RULES_GRADED",SOURCE_CONTAINER_HISTORY_FINAL_RULES_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FINAL GRAPH RULES VERIFIED] %s\n%!" name)source_container_history_final_rules_theorems;;
