(* The actual non-propositional firing guard forces the original typed
   major away from the proof point. Its guard invariant and valuation
   agreement are derived from accepted execution and retained metadata. *)
open Con_leche;;
open Graded_kernel;;
open Source_generated_stored_maps;;
open Source_accepted_runtime_selection;;
open Source_stored_rec_iota_exact_fits;;
open Source_rec_dispatch;;
open Source_runtime_major_value;;
open Source_class_union;;
open Source_stored_lfp_state;;
open Source_stored_lfp_shape;;
open Source_resolution_reading;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_eq_execution;;
open Source_generated_ctor_target_levels;;
open Source_checked_major_level_support;;
open Source_sort_accepted_recursor_state;;
open Source_stored_nonprop_caller_level;;
open Source_stored_carrier_nonpoint;;
let SOURCE_ACCEPTED_NONPROP_MAJOR = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row c j x actual count fields phi rho us calls d e result rl history hcalls hpins.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find shape 0 rows env in
   let tag=source_callRecursor rd c in let D=source_storedClassData blocks g rd tag in
   let m=source_storedClassMember blocks g rd tag in let major=source_getDefault(source_genClasses g)c source_defaultMajor in
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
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
   MEM rl(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row))) /\
   source_iotaCtorNeverProp out actual
    (FST(source_recFireComparands rl(cv_lparams(FST row))us(cv_lparams actual)(getAppArgs e)(source_rulePrefixAt shape i))) ==>
   ~(interp S next out(source_readAt d(source_nth(source_majorIdxAt shape i)(getAppArgs e)))phi rho=st_pt S)`,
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
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`source_passReading q`;`c:num`;`j:num`;`x:source_class_ctor`]SOURCE_PASS_SELECTED_CTOR_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`env:kenv`;`g:source_class_gen`;`source_blockK(source_passShape q)`;`rc:source_rec_shape`;`cvi:constant_val`;`c:num`;`FST(row:constant_val#source_target_major#kexpr list)`]SOURCE_CHECKED_MAJOR_LEVEL_PARAMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`hcalls:source_calls`;`hpins:nat_pin_set list`;`history:kdeclaration list`;`fe:source_full_env`;`source_core mode`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`np:num`;`env:kenv`;`find:kname->constant_info option`;`rows:(constant_val#source_target_major#kexpr list)list`]SOURCE_SORT_ACCEPTED_RECURSOR_STATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  (fun(asl,w as goal)->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`] in
    EVERY(List.map(fun(_,th)->ASSUME_TAC(REWRITE_RULE norm th))asl)goal) THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`;`source_consBlockRecsT find(source_passShape q)0 rows env`;`source_graphRecReadings S cval env blocks g(source_passReading q)rows`;`source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`;`source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`former:constant_val`;`caps:ind_caps`;`source_ctorVal x`;`source_ctorNumFields x`;`find:kname->constant_info option`;`FST(row:constant_val#source_target_major#kexpr list)`;`source_rulePrefixAt(source_passShape q)i`;`source_getDefault(source_genClasses g)c source_defaultMajor`;`SND(SND(row:constant_val#source_target_major#kexpr list))`;`rl:rec_rule`;`us:klevel list`;`getAppArgs e`;`phi:kname->num`]SOURCE_STORED_NONPROP_CALLER_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_ACCEPT_TAC(REWRITE_RULE[ASSUME `actual=source_ctorVal x`]
      (ASSUME `source_iotaCtorNeverProp(source_consBlockRecsT find(source_passShape q)0 rows env)actual
       (FST(source_recFireComparands rl(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))us(cv_lparams actual)(getAppArgs e)(source_rulePrefixAt(source_passShape q)i)))`));DISCH_TAC] THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_LFP_FORMER_RECORD](ASSUME `source_lfpFormerRecord S(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))(source_consBlockRecsT find(source_passShape q)0 rows env)(source_graphRecReadings S cval env blocks g(source_passReading q)rows)`))) THEN
  (fun goal->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
      ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
      ASSUME `interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho=v`;SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;SOURCE_CLASS_POINT;SOURCE_CLASS_CARRIER;SOURCE_CLASS_INDEX_SPACE] in
    (RULE_ASSUM_TAC(REWRITE_RULE norm) THEN REWRITE_TAC norm THEN EVERY(List.map ASSUME_TAC(List.filter(fun th->frees(concl th)<>[])norm)))goal) THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)`;`source_storedClassLevels blocks g(source_passReading q)(Level_substFn phi(source_recCommonLps(source_passShape q))us)`;`source_storedClassParams S cval env(Level_substFn phi(source_recCommonLps(source_passShape q))us)(\a. st_empty S)(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e)))g(source_passReading q)`;`source_storedClassMember blocks g(source_passReading q)`;`source_callRecursor(source_passReading q)c`;`MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)i)(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))`]SOURCE_CLASS_INDEX_MEMBER) THEN
  (fun goal->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
      ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
      ASSUME `interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho=v`;SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;SOURCE_CLASS_POINT;SOURCE_CLASS_CARRIER;SOURCE_CLASS_INDEX_SPACE] in REWRITE_TAC norm goal) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`;`(source_storedClassLevels blocks g(source_passReading q)(Level_substFn phi(source_recCommonLps(source_passShape q))us))(source_callRecursor(source_passReading q)c)`;`(source_storedClassParams S cval env(Level_substFn phi(source_recCommonLps(source_passShape q))us)(\a. st_empty S)(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_take(source_rulePrefixAt(source_passShape q)i)(getAppArgs e)))g(source_passReading q))(source_callRecursor(source_passReading q)c)`;`source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`;`source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)(Level_substFn phi(source_recCommonLps(source_passShape q))us))(source_storedClassMember blocks g(source_passReading q))(source_callRecursor(source_passReading q)c)(MAP(\a. interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d a)phi rho)(rule_drop(source_rulePrefixAt(source_passShape q)i)(rule_take(source_majorIdxAt(source_passShape q)i)(getAppArgs e))))`;`v:V`]SOURCE_STORED_CARRIER_NONPOINT) THEN
  (fun goal->let norm=[ASSUME `actual=source_ctorVal x`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
      ASSUME `source_rulePrefixAt(source_passShape q)i=LENGTH(source_genPrefix g)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `source_callClass(source_passReading q)(source_callRecursor(source_passReading q)c)=c`;
      ASSUME `interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt d(source_nth(source_majorIdxAt(source_passShape q)i)(getAppArgs e)))phi rho=v`;SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;SOURCE_CLASS_POINT;SOURCE_CLASS_CARRIER;SOURCE_CLASS_INDEX_SPACE] in REWRITE_TAC norm goal) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_accepted_nonprop_major_theorems=["SOURCE_ACCEPTED_NONPROP_MAJOR",SOURCE_ACCEPTED_NONPROP_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED NONPROP MAJOR VERIFIED] %s\n%!" name)source_accepted_nonprop_major_theorems;;
