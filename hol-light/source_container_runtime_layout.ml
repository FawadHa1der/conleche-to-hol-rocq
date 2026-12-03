(* The stored runtime row and actual accepted former checks agree on
   parameter, index and universe counts at the concrete class datum. *)
open Con_leche;;
open Source_container_callee_metadata;;
open Source_stored_rec_scope;;
open Source_stored_signature_execution;;
open Source_rec_indices;;
open Source_container_call_records;;
open Source_container_executed_call_member;;
open Source_generation_ready;;
open Source_container_lfp_state;;
open Source_block_telescope;;
open Source_prefix_entries;;
let SOURCE_CONTAINER_SELECTED_RUNTIME_LAYOUT = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g c np incoming gens rows recOf envR i row.
   let rd=source_passReading q in let shape=source_passShape q in
   let tag=source_callRecursor rd c in let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env shape tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_generationReady g /\
   source_classRecTysOk(source_core mode)env g(source_blockK shape)(source_bs_recs shape)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses rd)=INR rows /\
   source_nthOption rows i=SOME row /\ source_nthOption(source_readClasses rd)i=SOME c ==>
   MEM c(source_readClasses rd) /\ FST(SND row)=major /\
   source_rulePrefixAt shape i=LENGTH(source_genPrefix g) /\
   source_majorIdxAt shape i=source_rulePrefixAt shape i+LENGTH(source_lfpIndices D m) /\
   LENGTH(source_lfpIndices D m)=source_majorIdxAt shape i-source_rulePrefixAt shape i /\
   source_majorNumParams major=LENGTH(source_lfpParams D) /\ LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   ?rc cvi. source_nthOption(source_bs_recs shape)i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
    source_classRecTyOk(source_core mode)env g(source_blockK shape)rc cvi c=INR(FST row)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM c(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_readClasses(source_passReading q))i=SOME c` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`])(fst(strip_forall(concl SOURCE_CONTAINER_SELECTED_CALLEE_METADATA))))
    SOURCE_CONTAINER_SELECTED_CALLEE_METADATA) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`;`source_core mode`,`r:source_calls`])
    (fst(strip_forall(concl SOURCE_CONTAINER_EXECUTED_CALL_MEMBER))))SOURCE_CONTAINER_EXECUTED_CALL_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`g:source_class_gen`;
    `source_passReading q`;`c:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_CONTAINER_CLASS_CALL_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`gens:constant_val list`;`source_readClasses(source_passReading q)`;`source_core mode`;`env:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;`i:num`;
    `row:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `c0:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(c0:num)=c` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`envR:kenv`;`source_passShape q`;`g:source_class_gen`;`incoming:constant_val list`;
    `source_readClasses(source_passReading q)`;`gens:constant_val list`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `recOf:num->kname option`;`i:num`;`row:constant_val#source_target_major#kexpr list`]SOURCE_STORED_REC_LAYOUT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genPrefix g)=source_genNumParams g+LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY;SOURCE_PREFIX_BINDERS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `?rc cvi. source_nthOption(source_bs_recs(source_passShape q))i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
    source_classRecTyOk(source_core mode)env g(source_blockK(source_passShape q))rc cvi c=INR(FST(row:constant_val#source_target_major#kexpr list))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_CHECKED_SIGNATURE THEN
    MAP_EVERY EXISTS_TAC[`envR:kenv`;`source_readClasses(source_passReading q)`;`gens:constant_val list`;
      `rows:(constant_val#source_target_major#kexpr list)list`;`recOf:num->kname option`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_SUB2]);;
let source_container_runtime_layout_theorems=["SOURCE_CONTAINER_SELECTED_RUNTIME_LAYOUT",SOURCE_CONTAINER_SELECTED_RUNTIME_LAYOUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED RUNTIME LAYOUT VERIFIED] %s\n%!" name)source_container_runtime_layout_theorems;;
