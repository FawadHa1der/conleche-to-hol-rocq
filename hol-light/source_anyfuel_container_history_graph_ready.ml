(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_accepted_former_model;;
open Source_anyfuel_container_history_graph_member;;
open Source_anyfuel_prefix;;
open Source_block_shape;;
open Source_canonical_context;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_rec_value_model;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY = prove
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
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) ==>
   source_formersReady S env cval(source_graphRecAssignment S cval env blocks g(source_passReading q))0(MAP FST rows)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FORMERS_READY_BY_INDEX THEN
    MAP_EVERY X_GEN_TAC[`j:num`;`cv:constant_val`] THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `row:constant_val#source_target_major#kexpr list` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `!phi rho. ~MEM(cv_name cv)source_reservedBasisNames /\
      GradedDenoted S cval env(cv_type cv)phi rho /\ st_IsTy S(interp S cval env(cv_type cv)phi rho) /\
      st_mem S(source_graphRecAssignment S cval env blocks g(source_passReading q)j cv phi)
        (interp S cval env(cv_type cv)phi rho)` (LABEL_TAC "typed") THENL
     [MAP_EVERY X_GEN_TAC[`phi:kname->num`;`rho:num->V`] THEN
      MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
       `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`mode:source_mode`;`anyFuel:num`;
       `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;`g:source_class_gen`;
       `np:num`;`phi:kname->num`;`rho:num->V`;`incoming:constant_val list`;`gens:constant_val list`;
       `rows:(constant_val#source_target_major#kexpr list)list`;`recOf:num->kname option`;`envR:kenv`;
       `j:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_ASSIGNMENT_MEMBER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]];
      USE_THEN "typed" MP_TAC THEN
      REWRITE_TAC[ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`] THEN
      MESON_TAC[]]);;
let source_anyfuel_container_history_graph_ready_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY",SOURCE_ANYFUEL_CONTAINER_HISTORY_GRAPH_RECS_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_history_graph_ready_theorems;;
