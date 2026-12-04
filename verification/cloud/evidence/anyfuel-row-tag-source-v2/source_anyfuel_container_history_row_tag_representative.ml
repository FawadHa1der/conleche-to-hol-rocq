(* Additive source-only same-row reverse fitted-domain correspondence.
   The aligned successful type/rule loops select this exact j,row; the
   selected former lookup supplies one cv,caps pair throughout. Grading,
   motive, former metadata and arities are derived, not assumed as endpoints.
   Every spine uses the assignment's empty base. No kit, fuel bound,
   positive-index or tuple-injectivity premise is added. Uncompiled/unsealed. *)
open Con_leche;;
open Graded_kernel;;
open Source_anyfuel_container_history_services;;
open Source_container_history_state;;
open Source_context;;
open Source_constants;;
open Source_syntax;;
open Source_declaration_checks;;
open Source_rec_typecheck;;
open Source_rec_selected_assignment;;
open Source_selected_motive_run;;
open Source_anyfuel_container_callee_metadata;;
open Source_container_lfp_state;;
open Source_container_executed_call_member;;
open Source_container_call_records;;
open Source_stored_lfp_state;;
open Source_fitted_tag_recursor_representative;;
open Source_graph_rec_assignment;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys
  g np phi incoming gens rows recOf envR j row prefix i v.
 let rd=source_passReading q in
 let c=source_getDefault(source_readClasses rd)j 0 in
 let tag=source_callRecursor rd c in
 let data=source_storedClassData blocks g rd in
 let levels=source_storedClassLevels blocks g rd phi in
 let params=source_storedClassParams S cval env phi(\i. st_empty S)prefix g rd in
 let member=source_storedClassMember blocks g rd in
 let D=data tag in let m=member tag in
 let domain=source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member in
 SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\
 env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
 source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\
 source_lfpShapeCoverage priorBlocks /\
 blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
 source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\
 source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
 source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys
  (source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
 source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=
  INR(source_genFormerTys g) /\
 source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
 source_generationReady g /\ source_genSlots g=source_readSlots rd /\
 source_classRecTysOk(source_pureKnot mode anyFuel)env g(source_blockK(source_passShape q))
  (source_bs_recs(source_passShape q))incoming(source_readClasses rd)=INR gens /\
 source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g recOf gens
  (source_readClasses rd)=INR rows /\
 source_nthOption rows j=SOME row /\
 source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix /\
 st_mem S(c_unionTagged(st_core S)tag i v)domain ==>
 ?fvs major indices.
  source_nthOption(source_readClasses rd)j=SOME c /\
  source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
  source_classGenRecTy g c=SOME(cv_type(FST row)) /\
  i=source_classPoint S data levels member tag indices /\
  LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
  source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
   (levels tag)(params tag)(source_lfpIndices D m)indices /\
  source_spineFit S cval env phi(\i. st_empty S)(source_recursorFields g fvs major)
   (APPEND prefix(APPEND indices[v])) /\
  spine_apps S(source_graphRecAssignment S cval env blocks g rd j(FST row)phi)
   (APPEND prefix(APPEND indices[v]))=
   source_fittedGraphAt S cval env blocks phi(\i. st_empty S)g rd prefix
    (c_unionTagged(st_core S)tag i v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;
    `source_blockK(source_passShape q)`;`source_bs_recs(source_passShape q)`;
    `incoming:constant_val list`;`source_readClasses(source_passReading q)`;
    `gens:constant_val list`;`recOf:num->kname option`;
    `rows:(constant_val#source_target_major#kexpr list)list`;`j:num`;
    `row:constant_val#source_target_major#kexpr list`]SOURCE_STORED_REC_GENERATED_SIGNATURE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `fvs:kexpr list`
    (X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `source_getDefault(source_readClasses(source_passReading q))j 0=c` THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `source_callsSound S cval env phi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_gradedTy S cval env phi(\i. st_empty S)(cv_type(FST(row:constant_val#source_target_major#kexpr list)))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_CONST_TYPE THEN EXISTS_TAC `source_pureKnot mode anyFuel` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_closedWithParams(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))(cv_type(FST row))`
   ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_readAt 0(cv_type(FST(row:constant_val#source_target_major#kexpr list)))=cv_type(FST row)`
   ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN
   `GradedDenoted S cval env(source_readAt 0(cv_type(FST(row:constant_val#source_target_major#kexpr list))))
     phi(\i. st_empty S)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  SUBGOAL_THEN `?slot. source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot`
   (X_CHOOSE_THEN `slot:num` ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_PASS_SELECTED_MOTIVE THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `EnvModel_pred S env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;GEM_LEGACY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `current:source_lfp_datum`;`mode:source_mode`;`anyFuel:num`;`fe:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`c:num`;`np:num`]SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `current:source_lfp_datum`;`source_pureKnot mode anyFuel`;`fe:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`c:num`;`np:num`]SOURCE_CONTAINER_EXECUTED_CALL_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `blocks:source_lfp_datum list`;`g:source_class_gen`;`source_passReading q`;
    `c:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `blocks:source_lfp_datum list`;`phi:kname->num`;`\i:num. st_empty S`;
    `g:source_class_gen`;`source_passReading q`;`c:num`;`slot:num`;
    `fvs:kexpr list`;`major:kexpr`;`cv_type(FST(row:constant_val#source_target_major#kexpr list))`;
    `prefix:V list`;`cv:constant_val`;`caps:ind_caps`;`i:V`;`v:V`]
    SOURCE_FITTED_TAG_RECURSOR_REPRESENTATIVE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `indices:V list` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`] THEN
  ASM_REWRITE_TAC[SOURCE_GRAPH_REC_ASSIGNMENT;LET_DEF;LET_END_DEF]);;

let source_anyfuel_container_history_row_tag_representative_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL HISTORY ROW TAG REPRESENTATIVE VERIFIED] %s\n%!" name)
 source_anyfuel_container_history_row_tag_representative_theorems;;
