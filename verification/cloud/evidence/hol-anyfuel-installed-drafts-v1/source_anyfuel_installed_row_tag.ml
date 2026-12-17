(* Local derivation of prefix grading and installed row application at the substituted levels. Uncompiled source draft. *)
open Con_leche;;
open Source_anyfuel_container_history_services;;
open Source_context;;
open Source_constants;;
open Source_syntax;;
open Source_declaration_checks;;
open Source_rec_typecheck;;
open Source_rec_selected_assignment;;
open Source_selected_motive_run;;
open Source_checked_prefix_grading;;
open Source_anyfuel_installed_row;;
open Source_anyfuel_container_history_row_tag_representative;;

let SOURCE_ANYFUEL_ROW_PREFIX_GOOD = prove
 (`!S cval env mode anyFuel fe p isRec q g phi incoming gens rows recOf envR j row.
 let rd=source_passReading q in
 SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\
 source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\
 source_generationReady g /\ source_genSlots g=source_readSlots rd /\
 source_classRecTysOk(source_pureKnot mode anyFuel)env g(source_blockK(source_passShape q))
  (source_bs_recs(source_passShape q))incoming(source_readClasses rd)=INR gens /\
 source_classRecsRulesOk(source_pureKnot mode anyFuel)env envR g recOf gens
  (source_readClasses rd)=INR rows /\
 source_nthOption rows j=SOME row ==>
 source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))`,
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
  SUBGOAL_THEN `source_callsSound S cval env phi(source_pureKnot mode anyFuel)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `source_gradedTy S cval env phi(\i. st_empty S)(cv_type(FST(row:constant_val#source_target_major#kexpr list)))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASS_CONST_TYPE THEN EXISTS_TAC `source_pureKnot mode anyFuel` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN
   `source_closedWithParams(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))(cv_type(FST row))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP SOURCE_CHECK_CONSTANT_SCOPE
      (REWRITE_RULE[SOURCE_CLASS_CONST_ACCEPTANCE]th)));ALL_TAC] THEN
  SUBGOAL_THEN
   `source_readAt 0(cv_type(FST(row:constant_val#source_target_major#kexpr list)))=cv_type(FST row)`
   ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_CLOSE_NO_FVARS THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS]th))));ALL_TAC] THEN
  SUBGOAL_THEN
   `GradedDenoted S cval env(source_readAt 0(cv_type(FST(row:constant_val#source_target_major#kexpr list))))
     phi(\i. st_empty S)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_GRADEDTY]th)));ALL_TAC] THEN
  SUBGOAL_THEN `?slot. source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot`
   (X_CHOOSE_THEN `slot:num` ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_PASS_SELECTED_MOTIVE THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;
      `isRec:bool`;`q:source_block_pass`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;
    `c:num`;
    `slot:num`;
    `fvs:kexpr list`;
    `major:kexpr`;
    `cv_type(FST(row:constant_val#source_target_major#kexpr list))`;
    `S:st_ops`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `phi:kname->num`;
    `(\i:num. st_empty S)`]SOURCE_READY_RECURSOR_PREFIX_GRADED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;

let SOURCE_ANYFUEL_INSTALLED_ROW_TAG = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np phi incoming gens rows recOf envR j row prefix i v nested block us rho.
 let finalEnv=source_consBlockRecsT(Env_find env)(source_passShape q)0 rows env in
 let finalval=source_graphRecReadings S cval env blocks g(source_passReading q)rows in
 let psi=Level_substFn phi(cv_lparams(FST row))us in
 let rd=source_passReading q in
 let c=source_getDefault(source_readClasses rd)j 0 in
 let tag=source_callRecursor rd c in
 let data=source_storedClassData blocks g rd in
 let levels=source_storedClassLevels blocks g rd psi in
 let params=source_storedClassParams S cval env psi(\i. st_empty S)prefix g rd in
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
 source_genRecCheck(source_pureKnot mode anyFuel)env(source_passShape q)nested
    (source_passParams q)(source_passTable q)(source_passReading q)(source_passClasses q)
    (source_passFormers q)block=INR rows /\
 source_nthOption rows j=SOME row /\
 source_spineFit S cval env psi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix /\
 st_mem S(c_unionTagged(st_core S)tag i v)domain ==>
 Env_find finalEnv(cv_name(FST row))=
   SOME(CIRec(FST row)(source_majorIdxAt(source_passShape q)j)(source_rulePrefixAt(source_passShape q)j)
    (source_tgtStoredRules(Env_find env)(FST row)(source_rulePrefixAt(source_passShape q)j)
     (FST(SND row))(SND(SND row)))) /\
 source_goodFields S cval env psi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
 ?fvs major indices.
  source_nthOption(source_readClasses rd)j=SOME c /\
  source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
  source_classGenRecTy g c=SOME(cv_type(FST row)) /\
  i=source_classPoint S data levels member tag indices /\
  LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
  source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
   (levels tag)(params tag)(source_lfpIndices D m)indices /\
  source_spineFit S cval env psi(\i. st_empty S)(source_recursorFields g fvs major)
   (APPEND prefix(APPEND indices[v])) /\
  spine_apps S(interp S finalval finalEnv(EConst(cv_name(FST row))us)phi rho)
   (APPEND prefix(APPEND indices[v]))=
   source_fittedGraphAt S cval env blocks psi(\i. st_empty S)g rd prefix
    (c_unionTagged(st_core S)tag i v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `blocks:source_lfp_datum list`;
    `g:source_class_gen`;
    `q:source_block_pass`;
    `mode:source_mode`;
    `anyFuel:num`;
    `nested:bool`;
    `block:constant_info list`;
    `rows:(constant_val#source_target_major#kexpr list)list`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`;
    `phi:kname->num`;
    `rho:num->V`;
    `us:klevel list`]SOURCE_ANYFUEL_INSTALLED_ROW_READING) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "installed")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `mode:source_mode`;
    `anyFuel:num`;
    `fe:source_full_env`;
    `p:source_block_shape`;
    `isRec:bool`;
    `q:source_block_pass`;
    `g:source_class_gen`;
    `Level_substFn phi(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us`;
    `incoming:constant_val list`;
    `gens:constant_val list`;
    `rows:(constant_val#source_target_major#kexpr list)list`;
    `recOf:num->kname option`;
    `envR:kenv`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`]SOURCE_ANYFUEL_ROW_PREFIX_GOOD) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "installed" (fun th -> ONCE_REWRITE_TAC[th]) THEN
  MP_TAC(SPECL[`S:st_ops`;
    `priorval:kname->(kname->num)->V`;
    `priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;
    `env:kenv`;
    `blocks:source_lfp_datum list`;
    `current:source_lfp_datum`;
    `mode:source_mode`;
    `anyFuel:num`;
    `fe:source_full_env`;
    `p:source_block_shape`;
    `isRec:bool`;
    `q:source_block_pass`;
    `tys:kexpr list`;
    `g:source_class_gen`;
    `np:num`;
    `Level_substFn phi(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us`;
    `incoming:constant_val list`;
    `gens:constant_val list`;
    `rows:(constant_val#source_target_major#kexpr list)list`;
    `recOf:num->kname option`;
    `envR:kenv`;
    `j:num`;
    `row:constant_val#source_target_major#kexpr list`;
    `prefix:V list`;
    `i:V`;
    `v:V`]SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;

let source_anyfuel_installed_row_tag_theorems=[
 "SOURCE_ANYFUEL_ROW_PREFIX_GOOD",SOURCE_ANYFUEL_ROW_PREFIX_GOOD;
 "SOURCE_ANYFUEL_INSTALLED_ROW_TAG",SOURCE_ANYFUEL_INSTALLED_ROW_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL INSTALLED ROW TAG VERIFIED] %s\n%!" name)source_anyfuel_installed_row_tag_theorems;;
