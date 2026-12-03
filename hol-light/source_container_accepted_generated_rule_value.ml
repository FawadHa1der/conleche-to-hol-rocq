(* The actual installed recursive RHS computes the concrete graph step:
   checked parameter/field scopes, minor selection and all named recursive
   calls are derived from the executed accepted pipeline. *)
open Con_leche;;
open Source_container_accepted_named_ih_values;;
open Source_container_accepted_decoded_caller_selection;;
open Source_class_named_rule_value;;
open Source_minor_fields_support;;
open Source_pass_parameter_bindings;;
open Source_graph_rec_assignment;;
open Source_checked_prefix_support;;
open Source_class_graph;;
open Source_container_accepted_decoded_minor_support;;
open Source_generated_step;;
open Source_generated_callee_selection;;
open Source_hole_telescope;;
open Source_hole_spines;;
let SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_VALUE = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix stream gens rhs
     omega levels nested params tbl ms cvs block rows envR find.
   let graph=source_fittedGraphArguments S cval env blocks phi rho g(source_passReading q)prefix(k,(j,xs)) in
   phi=Level_substFn omega(source_recCommonLps(source_passShape q))levels /\ rho=(\i. st_empty S) /\
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
   source_genNumParams g=source_bs_nP(source_passShape q) /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))) /\
   env=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_core mode)env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs)) /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_classGenRule g (source_classRecOf(source_readClasses(source_passReading q))gens)(MAP LParam(source_recCommonLps(source_passShape q)))(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs /\
   source_fittedGraphKit S cval env blocks phi rho g(source_passReading q)prefix /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested params tbl(source_passReading q)ms cvs block=INR rows /\
   source_classRecsRulesOk(source_core mode)env envR g(source_classRecOf(source_readClasses(source_passReading q))gens)
    gens(source_readClasses(source_passReading q))=INR rows /\ source_genParams g=source_passParams q ==>
   spine_apps S(interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
     (source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt 0 rhs)phi rho)(APPEND prefix xs)=
   source_generatedStep S cval env phi
    (source_classPoint S(source_storedClassData blocks g(source_passReading q))
      (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))
    rho g(source_passReading q)prefix(k,(j,xs))graph`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_NAMED_IH_VALUES)))SOURCE_CONTAINER_ACCEPTED_NAMED_IH_VALUES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_CALLER_SELECTION))))SOURCE_CONTAINER_ACCEPTED_DECODED_CALLER_SELECTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ca:constant_val#num` ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_boundVariables(source_genParams g)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `source_genParams g=source_passParams q`] THEN
    MATCH_MP_TAC SOURCE_PASS_PARAMETER_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SOURCE_SPINE_FIT_LENGTH(ASSUME `source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix`)) THEN
    REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN DISCH_THEN MATCH_ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;
      `source_blockK(source_passShape q)`,`recK:num`;`stream:constant_val list`,`incoming:constant_val list`])
      (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT))))SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty0:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(ty0:kexpr)=ty` SUBST_ALL_TAC THENL
   [POP_ASSUM_LIST(fun ths->MAP_EVERY ASSUME_TAC(List.filter(fun th->is_eq(concl th) &&
      (aconv(rhs(concl th)) `SOME(ty0:kexpr)` || aconv(rhs(concl th)) `SOME(ty:kexpr)`))ths)) THEN
    ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MINOR_FIELDS_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`source_callClass(source_passReading q)k`;
      `source_callCtor g(source_passReading q)k j`;`ty:kexpr`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
      (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
      (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs))`) THEN
    REWRITE_TAC[SOURCE_CLASS_DECODED;FST;SND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_RECURSOR_COUNT THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
      `g:source_class_gen`;`source_blockK(source_passShape q)`;`stream:constant_val list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_readFields 0(source_genPrefix g))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_RECURSORS_PREFIX_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`source_bs_recs(source_passShape q)`;`source_core mode`;`source_blockK(source_passShape q)`;
      `stream:constant_val list`;`source_readClasses(source_passReading q)`;`gens:constant_val list`;`k:num`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_GRAPH_RECS_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`nested:bool`;`params:kexpr list`;`tbl:source_nest_ctor_nf list`;
      `ms:source_target_major list`;`cvs:constant_val list`;`block:constant_info list`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)phi rho
    (source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))(APPEND prefix xs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RETAINED_RULE_PREFIX_FIT THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_core mode`,`r:source_calls`;`env:kenv`,`metaEnv:kenv`;`source_passShape q`,`p:source_block_shape`;
    `source_passReading q`,`rd:source_class_read`;`source_genClasses g`,`ms:source_target_major list`;
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`cval:kname->(kname->num)->V`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`env:kenv`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`,`recOf:num->kname option`;
    `MAP LParam(source_recCommonLps(source_passShape q))`,`us:klevel list`;`res:kexpr`,`rest:kexpr`;`xs:V list`,`fields:V list`])
    (fst(strip_forall(concl SOURCE_CLASS_NAMED_RULE_VALUE))))SOURCE_CLASS_NAMED_RULE_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SOURCE_GENERATED_STEP;FST;SND] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_container_accepted_generated_rule_value_theorems=["SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_VALUE",SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED GENERATED RULE VALUE VERIFIED] %s\n%!" name)source_container_accepted_generated_rule_value_theorems;;
