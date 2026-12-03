(* The actual K preparation branch computes the accepted graph, even
   for proof-point majors. All runtime rule/constructor witnesses come
   from the executed dispatch; no preparation soundness is assumed. *)
open Con_leche;;

open Source_selected_k_iota;;
open Source_stored_rec_iota_rule;;
open Source_iota_facts;;
open Source_iota;;
open Source_rec_common_levels;;
let SOURCE_SELECTED_K_RULE_FLAG = prove
 (`!rules rl. source_recRuleK rules /\ MEM rl rules ==> rr_k rl`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_REC_RULE_K;MEM];ALL_TAC] THEN
  X_GEN_TAC `rl:rec_rule` THEN STRUCT_CASES_TAC(ISPEC `t:rec_rule list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_REC_RULE_K;MEM] THEN MESON_TAC[]);;
let SOURCE_EXECUTED_K_IOTA_EQUAL = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row phi rho us calls d e result Gamma history hcalls hpins.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=source_graphRecReadings S cval env blocks g rd rows in
   let out=source_consBlockRecsT find shape 0 rows env in
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
   source_recRuleK(source_tgtStoredRules find(FST row)(source_rulePrefixAt shape i)(FST(SND row))(SND(SND row))) /\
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
   source_nthOption rows i=SOME row /\
   getAppFn e=EConst(cv_name(FST row))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) /\
   find=Env_find env /\
   LENGTH Gamma=d /\ GSat S next out Gamma phi rho /\
   source_iotaGood S next out phi d Gamma rho e /\
   np=source_bs_nP shape /\ recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\ source_genParams g=source_passParams q ==>
   GradedDenoted S next out(source_readAt d result)phi rho /\
   interp S next out(source_readAt d result)phi rho=interp S next out(source_readAt d e)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_core mode`,`r:source_calls`;`source_passReading q`,`rd:source_class_read`;
    `source_passShape q`,`p:source_block_shape`;`source_passParams q`,`params:kexpr list`;
    `source_passTable q`,`tbl:source_nest_ctor_nf list`;`source_passClasses q`,`ms:source_target_major list`;
    `source_passFormers q`,`cvs:constant_val list`;`row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`])
    (fst(strip_forall(concl SOURCE_STORED_REC_IOTA_RULE))))SOURCE_STORED_REC_IOTA_RULE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `prepared:kexpr`(X_CHOOSE_THEN `cj:kname`(X_CHOOSE_THEN `usj:klevel list`
     (X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `count:num`(X_CHOOSE_THEN `fields:num`
      (X_CHOOSE_THEN `rl:rec_rule`(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `j:num`
       (X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC)))))))))))) THEN
  STRIP_ASSUME_TAC(MATCH_MP SOURCE_SELECTED_RULE_STORED
    (ASSUME `source_findRecRule(source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))
      (source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))
      (SND(SND(row:constant_val#source_target_major#kexpr list))))cj=SOME rl`)) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_core mode`,`r:source_calls`;`source_passReading q`,`rd:source_class_read`;
    `source_passShape q`,`p:source_block_shape`;`source_passParams q`,`params:kexpr list`;
    `source_passTable q`,`tbl:source_nest_ctor_nf list`;`source_passClasses q`,`ms:source_target_major list`;
    `source_passFormers q`,`cvs:constant_val list`;`i:num`,`j:num`;
    `row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`])
    (fst(strip_forall(concl SOURCE_ACCEPTED_REC_COMMON_LPS))))SOURCE_ACCEPTED_REC_COMMON_LPS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  (fun(asl,w as goal)->let norm=[ASSUME `cj=cv_name(source_ctorVal x)`;
      ASSUME `FST(SND(row:constant_val#source_target_major#kexpr list))=source_getDefault(source_genClasses g)c source_defaultMajor`;
      ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`] in
    EVERY(List.map(fun(_,th)->ASSUME_TAC(REWRITE_RULE norm th))asl)goal) THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `cj=cv_name(source_ctorVal x)`]
    (ASSUME `source_findRecRule(source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))
      (source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))
      (SND(SND(row:constant_val#source_target_major#kexpr list))))cj=SOME rl`)) THEN
  SUBGOAL_THEN `rr_k rl` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SELECTED_K_RULE_FLAG THEN
    EXISTS_TAC `source_tgtStoredRules find(FST(row:constant_val#source_target_major#kexpr list))
      (source_rulePrefixAt(source_passShape q)i)(FST(SND(row:constant_val#source_target_major#kexpr list)))
      (SND(SND(row:constant_val#source_target_major#kexpr list)))` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_SELECTED_K_IOTA_EQUAL)))SOURCE_SELECTED_K_IOTA_EQUAL) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_executed_k_iota_theorems=[
 "SOURCE_SELECTED_K_RULE_FLAG",SOURCE_SELECTED_K_RULE_FLAG;
 "SOURCE_EXECUTED_K_IOTA_EQUAL",SOURCE_EXECUTED_K_IOTA_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXECUTED K IOTA VERIFIED] %s\n%!" name)source_executed_k_iota_theorems;;
