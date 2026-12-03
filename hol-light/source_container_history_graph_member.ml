(* The concrete selected assignment inhabits its original checked raw
   signature. This supports prior generated recursors through the constructed history state; the concrete graph kit remains explicit. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Graded_kernel;;
open Source_constants;;
open Source_context;;
open Source_declaration_checks;;
open Source_graph_rec_assignment;;
open Source_rec_typecheck;;
open Source_syntax;;
open Source_value_install;;

open Source_container_history_state;;
open Source_rec_selected_assignment;;
open Source_container_graph_value;;
open Source_selected_motive_run;;
open Spine_model;;
let SOURCE_CONTAINER_HISTORY_GRAPH_ASSIGNMENT_MEMBER = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g np phi rho incoming gens rows recOf envR j row.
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
   source_nthOption rows j=SOME row /\
   (!prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) ==>
   ~MEM(cv_name(FST row))source_reservedBasisNames /\
   GradedDenoted S cval env(cv_type(FST row))phi rho /\ st_IsTy S(interp S cval env(cv_type(FST row))phi rho) /\
   st_mem S(source_graphRecAssignment S cval env blocks g(source_passReading q)j(FST row)phi)
    (interp S cval env(cv_type(FST row))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;`source_blockK(source_passShape q)`;
    `source_bs_recs(source_passShape q)`;`incoming:constant_val list`;`source_readClasses(source_passReading q)`;
    `gens:constant_val list`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `j:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_STORED_REC_GENERATED_SIGNATURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`
    (X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_callsSound S cval env phi(source_core mode)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(cv_type(FST(row:constant_val#source_target_major#kexpr list))) /\
    source_gradedTy S cval env phi(\i. st_empty S)(cv_type(FST row))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_CLASS_CONST_TYPE THEN EXISTS_TAC `source_core mode` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))(cv_type(FST row))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0(cv_type(FST(row:constant_val#source_target_major#kexpr list)))=cv_type(FST row)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `?slot. source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot`
    (X_CHOOSE_THEN `slot:num` ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_PASS_SELECTED_MOTIVE THEN MAP_EVERY EXISTS_TAC
     [`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `EnvModel_pred S env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;GEM_LEGACY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`mode:source_mode`;
    `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`c:num`;`np:num`;`phi:kname->num`;`\i:num. st_empty S`;`slot:num`;
    `fvs:kexpr list`;`major:kexpr`;`cv_type(FST(row:constant_val#source_target_major#kexpr list))`]
    SOURCE_CONTAINER_ACCEPTED_GRAPH_RECURSOR_VALUE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_CONST_RUN];
    ASM_MESON_TAC[SOURCE_GRADEDTY];
    ASM_MESON_TAC[SOURCE_GRADEDTY];
    ASM_REWRITE_TAC[SOURCE_GRAPH_REC_ASSIGNMENT;LET_DEF;LET_END_DEF] THEN
    SUBGOAL_THEN `interp S cval env(cv_type(FST(row:constant_val#source_target_major#kexpr list)))phi rho=
      interp S cval env(cv_type(FST row))phi(\i. st_empty S)`
     (fun th->SUBST1_TAC(REWRITE_RULE[ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`]th)) THENL
     [MATCH_MP_TAC SOURCE_CLOSED_READING THEN EXISTS_TAC `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MP_TAC THEN ASM_REWRITE_TAC[]]]);;
let source_container_history_graph_member_theorems=["SOURCE_CONTAINER_HISTORY_GRAPH_ASSIGNMENT_MEMBER",SOURCE_CONTAINER_HISTORY_GRAPH_ASSIGNMENT_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH ASSIGNMENT MEMBER VERIFIED] %s\n%!" name)source_container_history_graph_member_theorems;;
