(* Accepted rule checking supplies a successful generator run for the exact
   constructor decoded from the installed carrier. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_checked_rule_inputs;;
open Source_container_decoded_value_record;;
open Source_generated_caller_selection;;
open Source_generated_callee_selection;;
open Source_pass_class_bounds;;
open Source_generated_call_data;;
open Source_class_graph;;
open Source_nest_context;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
let SOURCE_CONTAINER_PASS_DECODED_RULE_RUN = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g k j u xs phi rho prefix recK stream gens envR rules.
   env=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs)) /\
   source_classRecTysOk r env g recK(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses(source_passReading q))gens)
    gens(source_readClasses(source_passReading q))=INR rules ==>
   ?rhs. source_classGenRule g(source_classRecOf(source_readClasses(source_passReading q))gens)
    (MAP LParam(cv_lparams(EL k gens)))(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;
    `source_bs_nP(source_passShape q)`,`np:num`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD))))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(source_callCtor g(source_passReading q)k j)
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`(cv:constant_val,nf:num)`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_RECURSOR_COUNT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
      `env:kenv`;`g:source_class_gen`;`recK:num`;`stream:constant_val list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_callClass(source_passReading q)k=EL k(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_CALL_CLASS;SOURCE_GET_DEFAULT];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`;`gens:constant_val list`;
    `source_readClasses(source_passReading q)`;`rules:(constant_val#source_target_major#kexpr list)list`;
    `k:num`;`source_callCtor g(source_passReading q)k j`]SOURCE_CHECKED_RECURSOR_RULE_INPUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let source_container_decoded_rule_theorems=["SOURCE_CONTAINER_PASS_DECODED_RULE_RUN",SOURCE_CONTAINER_PASS_DECODED_RULE_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED DECODED RULE VERIFIED] %s\n%!" name)source_container_decoded_rule_theorems;;
