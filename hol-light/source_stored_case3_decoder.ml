(* Decode the actual original major of a successful own or nested guarded rule.
   Runtime semantic fits are recovered from the accepted signature; the
   only preparation premise is its separately tracked reduction claim. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_class_union;;
open Source_accepted_runtime_selection;;
open Source_stored_rec_iota_exact_fits;;
open Source_runtime_case3_decoder;;
open Source_rec_dispatch;;
open Source_runtime_major_value;;
open Source_generated_ctor_target_levels;;
open Source_generated_class_bounds;;
open Source_pass_own_major_prefix;;
open Source_generation_ready;;
open Source_prefix_entries;;
let SOURCE_ACCEPTED_STORED_CASE3_DECODED = prove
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
   source_genParams g=source_passParams q /\ source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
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
   source_callsSound S next out phi calls /\ LENGTH Gamma=d /\ GSat S next out Gamma phi rho /\
   source_iotaGood S next out phi d Gamma rho e /\
   source_redClaim S next out phi d(source_nth(source_majorIdxAt shape i)(getAppArgs e))prepared /\
   getAppFn prepared=EConst(cv_name(source_ctorVal x))usj /\
   MEM rl(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row))) /\
   rr_ctorParams rl=source_majorNumParams major /\ rr_nfields rl=source_ctorNumFields x /\
   LENGTH(getAppArgs prepared)=rr_ctorParams rl+rr_nfields rl /\
   source_iotaCase3 out rl actual(FST(source_recFireComparands rl(cv_lparams(FST row))us(cv_lparams actual)(getAppArgs e)(source_rulePrefixAt shape i))) /\
   source_fireCheck mode calls out d(FST row)(source_majorIdxAt shape i)(source_rulePrefixAt shape i)rl actual us usj
    (getAppArgs e)(getAppArgs prepared)=INR T ==>
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd(Level_substFn phi(source_recCommonLps shape)us))
    (source_storedClassParams S cval env(Level_substFn phi(source_recCommonLps shape)us)(\a. st_empty S)
      (MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt shape i)(getAppArgs e)))g rd)
    (source_storedClassMember blocks g rd)
    (c_unionTagged(st_core S)tag
      (source_classPoint S(source_storedClassData blocks g rd)
        (source_storedClassLevels blocks g rd(Level_substFn phi(source_recCommonLps shape)us))
        (source_storedClassMember blocks g rd)tag
        (MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt shape i)(rule_take(source_majorIdxAt shape i)(getAppArgs e)))))
      (interp S next out(source_readAt d(source_nth(source_majorIdxAt shape i)(getAppArgs e)))phi rho))
    (tag,(j,MAP(\a. interp S next out(source_readAt d a)phi rho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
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
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`env:kenv`;`tys:kexpr list`;
    `g:source_class_gen`;`source_passReading q`;`c:num`;`j:num`;`x:source_class_ctor`]SOURCE_PASS_SELECTED_CTOR_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `c<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`env:kenv`;`tys:kexpr list`;
      `g:source_class_gen`;`source_callRecursor(source_passReading q)c`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_majorMember(source_getDefault(source_genClasses g)c source_defaultMajor)=NONE) ==>
    source_boundVariables(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
    LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=rr_ctorParams rl /\
    LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))<=source_rulePrefixAt(source_passShape q)i` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`env:kenv`;`tys:kexpr list`;
      `g:source_class_gen`;`c:num`]SOURCE_PASS_OWN_MAJOR_PREFIX) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_ACCEPT_TAC(TRANS(ASSUME `LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`)
       (SYM(ASSUME `rr_ctorParams rl=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`)));
      MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_GENERATION_READY];DISCH_TAC] THEN
      REWRITE_TAC[ASSUME `source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)=source_passParams q`;
        ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
        ASSUME `LENGTH(source_genPrefix g)=LENGTH(source_genParams g)+LENGTH(source_genSlots g)`;
        ASSUME `source_genParams g=source_passParams q`;LE_ADD]];ALL_TAC] THEN
  (fun goal->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `rr_ctorParams rl=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`;
      ASSUME `rr_nfields rl=source_ctorNumFields x`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
      ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
      ASSUME `interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho=v`;
      SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;SOURCE_CLASS_POINT] in
    (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN REWRITE_TAC norm THEN EVERY(List.map ASSUME_TAC(List.filter(fun th->frees(concl th)<>[])norm)))goal) THEN
  MP_TAC(SPECL(List.map(vsubst[`source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`D:source_lfp_datum`;
    `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`m:num`;
    `source_ctorVal x`,`cv:constant_val`;
    `source_ctorNumFields x`,`nf:num`;
    `usj:klevel list`,`us:klevel list`;
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`cval:kname->(kname->num)->V`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`,`env:kenv`;
    `calls:source_calls`,`r:source_calls`;
    `FST(row:constant_val#source_target_major#kexpr list)`,`rcv:constant_val`;
    `source_majorIdxAt(source_passShape q)i`,`mI:num`;
    `source_rulePrefixAt(source_passShape q)i`,`rp:num`;
    `us:klevel list`,`rus:klevel list`;
    `getAppArgs e`,`args:kexpr list`;
    `getAppArgs prepared`,`margs:kexpr list`;
    `source_recFireComparands rl(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us(cv_lparams(source_ctorVal x))(getAppArgs e)(source_rulePrefixAt(source_passShape q)i)`,`cmp:klevel list#kexpr list`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))))(getAppArgs prepared))`,`values:V list`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))`,`xs:V list`;
    `LENGTH(source_readClasses(source_passReading q))`,`count:num`;
    `source_storedClassData blocks g(source_passReading q)`,`data:num->source_lfp_datum`;
    `source_storedClassLevels blocks g(source_passReading q)(Level_substFn phi(source_recCommonLps(source_passShape q))us)`,`levels:num->kname->num`;
    `source_storedClassParams S cval env(Level_substFn phi(source_recCommonLps(source_passShape q))us)(\a. st_empty S)(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e)))g(source_passReading q)`,`params:num->num->V`;
    `source_storedClassMember blocks g(source_passReading q)`,`member:num->num`;
    `source_callRecursor(source_passReading q)c`,`k:num`;
    `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`,`n:kname`;
    `cval:kname->(kname->num)->V`,`oldval:kname->(kname->num)->V`;
    `env:kenv`,`oldenv:kenv`;
    `source_getDefault(source_genClasses g)c source_defaultMajor`,`major:source_target_major`;
    `source_core mode`,`cr:source_calls`;
    `env:kenv`,`cenv:kenv`;
    `source_blockK(source_passShape q)`,`depth:num`;
    `cvi:constant_val`,`incoming:constant_val`;
    `SND(SND(row:constant_val#source_target_major#kexpr list))`,`rhss:kexpr list`;
    `cv_name(FST(row:constant_val#source_target_major#kexpr list))`,`name:kname`;
    `source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))(source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))(SND(SND(row:constant_val#source_target_major#kexpr list)))`,`rules:rec_rule list`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e))`,`prefix:V list`;
    `MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)i)(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))`,`indices:V list`;
    `\i:num. st_empty S`,`base:num->V`;
    `cv_type(FST(row:constant_val#source_target_major#kexpr list))`,`ty:kexpr`;
    `MAP(\a. interp S cval env(source_readAt(source_rulePrefixAt(source_passShape q)i)a)(Level_substFn phi(source_recCommonLps(source_passShape q))us)(source_consValues(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e)))(\i. st_empty S)))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,`target:V list`])
    (fst(strip_forall(concl SOURCE_CASE3_PREPARED_DECODED))))SOURCE_CASE3_PREPARED_DECODED) THEN
  (fun goal->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `rr_ctorParams rl=LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)))`;
      ASSUME `rr_nfields rl=source_ctorNumFields x`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
      ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
      ASSUME `interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho=v`;
      SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;SOURCE_CLASS_POINT] in REWRITE_TAC norm goal) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_stored_case3_decoder_theorems=["SOURCE_ACCEPTED_STORED_CASE3_DECODED",SOURCE_ACCEPTED_STORED_CASE3_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CASE3 DECODER VERIFIED] %s\n%!" name)source_stored_case3_decoder_theorems;;
