(* The actual selected rule computes the accepted graph for any nonpoint
   major. Preparation supplies argument readiness without a case-3 guard. *)
open Con_leche;;
open Source_accepted_runtime_selection;;
open Source_runtime_major_value;;
open Source_stored_rec_iota_exact_fits;;
open Source_stored_nonpoint_decoder;;
open Source_prepared_nonpoint_ready;;
open Source_comparison_values;;
open Source_iota_fit;;
open Graded_kernel;;
open Source_builtin_state;;
open Source_stored_graph_input_domain;;
open Source_runtime_selected_result;;
open Source_stored_rec_iota_graph_point;;
open Source_accepted_stored_rule_result;;
let SOURCE_SELECTED_NONPOINT_IOTA_EQUAL = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row c j x actual count fields phi rho us calls d e result Gamma prepared rl usj.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find shape 0 rows env in
   let tag=source_callRecursor rd c in let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) /\
   source_rulesScoped env /\ source_lfpInjectionCoverage S blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorReturnArityCoverage env blocks /\
   source_classesCtors(source_core mode)env shape tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_nthOption rows i=SOME row /\ source_nthOption(source_readClasses rd)i=SOME c /\
   source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
   Env_find out(cv_name(source_ctorVal x))=SOME(CICtor actual count fields) /\
   getAppFn e=EConst(cv_name(FST row))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) /\
   LENGTH Gamma=d /\ GSat S next out Gamma phi rho /\
   source_iotaGood S next out phi d Gamma rho e /\
   source_redClaim S next out phi d(source_nth(source_majorIdxAt shape i)(getAppArgs e))prepared /\
   getAppFn prepared=EConst(cv_name(source_ctorVal x))usj /\
   MEM rl(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row))) /\
   rr_ctorParams rl=source_majorNumParams major /\ rr_nfields rl=source_ctorNumFields x /\
   LENGTH(getAppArgs prepared)=rr_ctorParams rl+rr_nfields rl /\
   ~(interp S next out(source_readAt d(source_nth(source_majorIdxAt shape i)(getAppArgs e)))phi rho=st_pt S) /\
   np=source_bs_nP shape /\ recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\ source_genParams g=source_passParams q /\
   source_prepareMajor mode calls out d(cv_name(FST row))
    (source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row)))
    (source_nth(source_majorIdxAt shape i)(getAppArgs e))=INR prepared /\
   source_findRecRule(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row)))
    (cv_name(source_ctorVal x))=SOME rl /\
   source_classGenRule g recOf(MAP LParam(source_recCommonLps shape))c x=SOME(rr_rhs rl) /\
   source_callCtor g rd tag j=x ==>
   GradedDenoted S next out(source_readAt d result)phi rho /\
   interp S next out(source_readAt d result)phi rho=interp S next out(source_readAt d e)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EnvModel_pred S env cval` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_builtinState S cval env`) THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN MESON_TAC[GEM_LEGACY];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_RUNTIME_CTOR_SELECTION)))SOURCE_ACCEPTED_RUNTIME_CTOR_SELECTION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(fun th->let cs=CONJUNCTS th in EVERY(List.map ASSUME_TAC(List.rev(tl(List.rev cs)))) THEN
    MP_TAC(List.hd(List.rev cs))) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL(List.map(vsubst[`i:num`,`j:num`])
    (fst(strip_forall(concl SOURCE_STORED_REC_IOTA_EXACT_FITS))))SOURCE_STORED_REC_IOTA_EXACT_FITS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `maj:kexpr`
    (X_CHOOSE_THEN `slot:num`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(c0:num)=c` SUBST_ALL_TAC THENL [MATCH_ACCEPT_TAC(REWRITE_RULE[injectivity "option"](TRANS
     (SYM(ASSUME `source_nthOption(source_readClasses(source_passReading q))i=SOME(c0:num)`))
     (ASSUME `source_nthOption(source_readClasses(source_passReading q))i=SOME(c:num)`)));ALL_TAC] THEN
  MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`source_consBlockRecsT find(source_passShape q)0 rows env`;`d:num`;`e:kexpr`;`result:kexpr`;
    `cv_name(FST(row:constant_val#source_target_major#kexpr list))`;`us:klevel list`;`FST(row:constant_val#source_target_major#kexpr list)`;`source_majorIdxAt(source_passShape q)i`;`source_rulePrefixAt(source_passShape q)i`;`source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))(source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))(SND(SND(row:constant_val#source_target_major#kexpr list)))`]
    Source_rec_dispatch.SOURCE_STORED_RECURSOR_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`getAppArgs e`;`\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho`;`MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e))`;`MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)i)(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))`;`v:V`;`source_majorIdxAt(source_passShape q)i`]SOURCE_RULE_INPUT_MAJOR) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `source_majorIdxAt(source_passShape q)i=LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list)`;
      ASSUME `LENGTH(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e)))=LENGTH(source_genPrefix g)`;
      ASSUME `LENGTH(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)i)(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e))))=LENGTH(fvs:kexpr list)`]];BETA_TAC THEN DISCH_TAC] THEN
  SUBGOAL_THEN `rr_ctorParams rl=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC(TRANS
      (ASSUME `rr_ctorParams rl=source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor)`)
      (ASSUME `source_majorNumParams(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`));ALL_TAC] THEN
  SUBGOAL_THEN `source_rulePrefixAt(source_passShape q)i<=LENGTH(getAppArgs e)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(getAppArgs e)=source_majorIdxAt(source_passShape q)i+1`;
      ASSUME `source_majorIdxAt(source_passShape q)i=source_rulePrefixAt(source_passShape q)i+LENGTH(source_lfpIndices(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))(source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`;
      GSYM ADD_ASSOC;LE_ADD];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_STORED_NONPOINT_DECODED)))SOURCE_ACCEPTED_STORED_NONPOINT_DECODED) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`i:num`,`j:num`])
    (fst(strip_forall(concl SOURCE_STORED_GRAPH_INPUT_DOMAIN))))SOURCE_STORED_GRAPH_INPUT_DOMAIN) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_compareReady S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho e` ASSUME_TAC THENL
   [STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD](ASSUME `source_iotaGood S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho e`)) THEN
    REWRITE_TAC[SOURCE_COMPARE_READY] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_compareReady S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho)(getAppArgs e)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_COMPARE_ARGS THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_majorIdxAt(source_passShape q)i<LENGTH(getAppArgs e)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `LENGTH(getAppArgs e)=source_majorIdxAt(source_passShape q)i+1`;GSYM ADD1;LT];ALL_TAC] THEN
  SUBGOAL_THEN `source_compareReady S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MATCH_MP(SPECL[`getAppArgs e`;`source_majorIdxAt(source_passShape q)i`]SOURCE_NTH_IN_RANGE_EL)(ASSUME `source_majorIdxAt(source_passShape q)i<LENGTH(getAppArgs e)`)] THEN
    MATCH_ACCEPT_TAC(MATCH_MP(SPEC `source_majorIdxAt(source_passShape q)i`(REWRITE_RULE[GSYM ALL_EL](ASSUME `ALL(source_compareReady S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)phi d Gamma rho)(getAppArgs e)`)))(ASSUME `source_majorIdxAt(source_passShape q)i<LENGTH(getAppArgs e)`));ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_graphRecReadings S cval env blocks g(source_passReading q)rows`;`source_consBlockRecsT find(source_passShape q)0 rows env`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)`;`prepared:kexpr`]SOURCE_PREPARED_NONPOINT_READY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`env:kenv`;
    `cv_name(FST(row:constant_val#source_target_major#kexpr list))`,`n:kname`;
    `FST(row:constant_val#source_target_major#kexpr list)`,`rcv:constant_val`;
    `source_majorIdxAt(source_passShape q)i`,`mI:num`;`source_rulePrefixAt(source_passShape q)i`,`rp:num`;
    `source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))(source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))(SND(SND(row:constant_val#source_target_major#kexpr list)))`,`rules:rec_rule list`;
    `cv_name(source_ctorVal x)`,`cn:kname`;`usj:klevel list`,`cus:klevel list`])
    (fst(strip_forall(concl SOURCE_RUNTIME_SELECTED_RESULT))))SOURCE_RUNTIME_SELECTED_RESULT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_core mode`,`r:source_calls`;`source_passReading q`,`rd:source_class_read`;
    `source_passShape q`,`p:source_block_shape`;`source_passParams q`,`params:kexpr list`;
    `source_passTable q`,`tbl:source_nest_ctor_nf list`;`source_passClasses q`,`ms:source_target_major list`;
    `source_passFormers q`,`cvs:constant_val list`;`row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`;
    `i:num`,`j:num`])
    (fst(strip_forall(concl SOURCE_STORED_REC_IOTA_GRAPH_POINT))))SOURCE_STORED_REC_IOTA_GRAPH_POINT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:num`(X_CHOOSE_THEN `fvs1:kexpr list`(X_CHOOSE_THEN `major1:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(c1:num)=c` SUBST_ALL_TAC THENL
   [MATCH_ACCEPT_TAC(REWRITE_RULE[injectivity "option"](TRANS
     (SYM(ASSUME `source_nthOption(source_readClasses(source_passReading q))i=SOME(c1:num)`))
     (ASSUME `source_nthOption(source_readClasses(source_passReading q))i=SOME(c:num)`)));ALL_TAC] THEN
  (fun goal->let norm=[ASSUME `np=source_bs_nP(source_passShape q)`;
    ASSUME `recOf=source_classRecOf(source_readClasses(source_passReading q))gens`;
    ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
    ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
    ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
    ASSUME `source_callCtor g(source_passReading q)(source_callRecursor(source_passReading q)c)j=x`] in
    (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN EVERY(List.map ASSUME_TAC norm))goal) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_callRecursor(source_passReading q)c`,`k:num`;
    `c_unionTagged(st_core S)(source_callRecursor(source_passReading q)c)
      (source_classPoint S(source_storedClassData blocks g(source_passReading q))
       (source_storedClassLevels blocks g(source_passReading q)(Level_substFn phi(source_recCommonLps(source_passShape q))us))
       (source_storedClassMember blocks g(source_passReading q))(source_callRecursor(source_passReading q)c)
       (MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)
         (rule_drop(LENGTH(source_genPrefix g))(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))))
      (interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho)`,`u:V`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))`,`xs:V list`;
    `Level_substFn phi(source_recCommonLps(source_passShape q))us`,`phi:kname->num`;
    `\i:num. st_empty S`,`rho:num->V`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(LENGTH(source_genPrefix g))(getAppArgs e))`,`prefix:V list`;
    `incoming:constant_val list`,`stream:constant_val list`;`rr_rhs rl`,`rhs:kexpr`;
    `phi:kname->num`,`omega:kname->num`;`us:klevel list`,`levels:klevel list`;
    `rho:num->V`,`localrho:num->V`;`getAppArgs e`,`args:kexpr list`])
    (fst(strip_forall(concl SOURCE_ACCEPTED_STORED_RULE_RESULT))))SOURCE_ACCEPTED_STORED_RULE_RESULT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  REWRITE_TAC[ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
    ASSUME `source_callCtor g(source_passReading q)(source_callRecursor(source_passReading q)c)j=x`;
    ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
      (fun ((asl,w) as goal)->let l,r=dest_eq w in
        let eq v=List.find(fun th->is_eq(concl th) && lhs(concl th)=v)(List.map snd asl) in
        ACCEPT_TAC(TRANS(eq l)(SYM(eq r)))goal)]]);;
let source_selected_nonpoint_iota_theorems=["SOURCE_SELECTED_NONPOINT_IOTA_EQUAL",SOURCE_SELECTED_NONPOINT_IOTA_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED NONPOINT IOTA VERIFIED] %s\n%!" name)source_selected_nonpoint_iota_theorems;;
