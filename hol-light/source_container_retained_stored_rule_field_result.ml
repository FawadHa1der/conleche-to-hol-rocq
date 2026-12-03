(* A historical selected rule consumes the actual prefix and constructor fields.
   Its retained closed body is transported independently of current arguments;
   unused prepared parameters, including proof-point K parameters, need no grading. *)
open Con_leche;;
open Source_block_telescope;;
open Source_checked_rule_closed;;
open Source_comparison_values;;
open Source_constants;;
open Source_generated_callee_selection;;
open Source_syntax;;

open Source_final_rule_grading;;
open Source_retained_checked_rule_grading;;
open Recursor_transfer;;
open Source_container_accepted_generated_rule_slots;;
open Source_container_accepted_generated_graph_equation;;
open Source_stored_rule_result_grading;;
open Source_stored_rule_result_value;;

let SOURCE_CONTAINER_RETAINED_STORED_RULE_FIELD_RESULT = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix stream gens rhs
     omega levels nested block rows envR find i row rl d localrho args prepared result Gamma runtimeVal runtimeEnv.
   let next=runtimeVal in
   let out=runtimeEnv in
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
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   source_classRecsRulesOk(source_core mode)env envR g(source_classRecOf(source_readClasses(source_passReading q))gens)
    gens(source_readClasses(source_passReading q))=INR rows /\ source_genParams g=source_passParams q /\
   (!psi. source_callsSound S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)envR psi(source_core mode)) /\
   GradedTransfer S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)next out /\
   envR=source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env /\
   source_nthOption rows i=SOME row /\
   MEM rl(source_tgtStoredRules find(FST row)(LENGTH(source_genPrefix g))(FST(SND row))(SND(SND row))) /\
   rhs=rr_rhs rl /\ cv_lparams(FST row)=source_recCommonLps(source_passShape q) /\
   LENGTH levels=LENGTH(source_recCommonLps(source_passShape q)) /\
   prefix=MAP(\a. interp S next out(source_readAt d a)omega localrho)(rule_take(LENGTH(source_genPrefix g))args) /\
   xs=MAP(\a. interp S next out(source_readAt d a)omega localrho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared)) /\
   ALL(source_compareReady S next out omega d Gamma localrho)args /\
   ALL(source_compareReady S next out omega d Gamma localrho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared)) /\
   result=mkAppN(source_instantiateLevels(cv_lparams(FST row))levels(rr_rhs rl))
     (APPEND(rule_take(LENGTH(source_genPrefix g))args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))) ==>
   GradedDenoted S next out(source_readAt d result)omega localrho /\
   interp S next out(source_readAt d result)omega localrho=
    source_fittedGraphAt S cval env blocks phi rho g(source_passReading q)prefix u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_RECURSOR_COUNT THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;
      `g:source_class_gen`;`source_blockK(source_passShape q)`;`stream:constant_val list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)envR phi(source_core mode)` ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC(SPEC `phi:kname->num`(ASSUME
     `!psi. source_callsSound S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)envR psi(source_core mode)`));ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_graphRecReadings S cval env blocks g(source_passReading q)rows`,`cval:kname->(kname->num)->V`;
    `env:kenv`,`envT:kenv`;`source_core mode`,`r:source_calls`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`,`recOf:num->kname option`;
    `source_readClasses(source_passReading q)`,`classes:num list`;`source_genClasses g`,`ms:source_target_major list`;
    `source_passShape q`,`p:source_block_shape`])
    (fst(strip_forall(concl SOURCE_RECS_RULES_FINAL_GRADED))))SOURCE_RECS_RULES_FINAL_GRADED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_graphRecReadings S cval env blocks g(source_passReading q)rows`;
    `source_consBlockRecsT find(source_passShape q)0 rows env`;`runtimeVal:kname->(kname->num)->V`;`runtimeEnv:kenv`;
    `rows:(constant_val#source_target_major#kexpr list)list`;`phi:kname->num`]SOURCE_GRADED_RULE_ROWS_TRANSFER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `MEM(row:constant_val#source_target_major#kexpr list)rows` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption rows i=SOME(row:constant_val#source_target_major#kexpr list)` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `!base. GradedDenoted S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)(rr_rhs rl)phi base` ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`FST(row:constant_val#source_target_major#kexpr list)`;`LENGTH(source_genPrefix g)`;
      `FST(SND(row:constant_val#source_target_major#kexpr list))`;`SND(SND(row:constant_val#source_target_major#kexpr list))`;`rl:rec_rule`;
      `\rhs. !base. GradedDenoted S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)(source_consBlockRecsT find(source_passShape q)0 rows env)rhs phi base`]SOURCE_STORED_RHS_PROPERTY) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[ALL_MEM]];DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))(rr_rhs rl)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_RULE_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;
      `source_classRecOf(source_readClasses(source_passReading q))gens`;
      `gens:constant_val list`;`source_readClasses(source_passReading q)`;
      `rows:(constant_val#source_target_major#kexpr list)list`;`i:num`;`find:kname->constant_info option`;`LENGTH(source_genPrefix g)`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0(rr_rhs rl)=rr_rhs rl` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS](ASSUME
      `source_closedWithParams(cv_lparams(FST(row:constant_val#source_target_major#kexpr list)))(rr_rhs rl)`)) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
    (source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt 0 rhs)phi rho` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `rhs=rr_rhs rl`;ASSUME `source_readAt 0(rr_rhs rl)=rr_rhs rl`] THEN
    MATCH_ACCEPT_TAC(SPEC `rho:num->V`(ASSUME
      `!base. GradedDenoted S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
       (source_consBlockRecsT find(source_passShape q)0 rows env)(rr_rhs rl)phi base`));ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passParams q`,`params:kexpr list`;`source_passTable q`,`tbl:source_nest_ctor_nf list`;
    `source_passClasses q`,`ms:source_target_major list`;`source_passFormers q`,`cvs:constant_val list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_SLOTS))))SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_SLOTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`source_readAt 0 rhs`;`phi:kname->num`;`rho:num->V`]
    (REWRITE_RULE[GradedTransfer](ASSUME
      `GradedTransfer S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
        (source_consBlockRecsT find(source_passShape q)0 rows env)runtimeVal runtimeEnv`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `spine_slots S(interp S runtimeVal runtimeEnv(source_readAt 0 rhs)phi rho)(APPEND prefix xs)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `interp S runtimeVal runtimeEnv(source_readAt 0 rhs)phi rho=
      interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
       (source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt 0 rhs)phi rho`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S(runtimeVal)(runtimeEnv)(source_readAt d a)omega localrho)
    (APPEND(rule_take(LENGTH(source_genPrefix g))args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`runtimeVal:kname->(kname->num)->V`;`runtimeEnv:kenv`;`omega:kname->num`;`d:num`;`Gamma:kexpr list`;`localrho:num->V`;
      `args:kexpr list`;`LENGTH(source_genPrefix g)`]SOURCE_COMPARE_TAKE_DROP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
    REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ALL(source_compareReady S runtimeVal runtimeEnv omega d Gamma localrho)(rule_take(LENGTH(source_genPrefix g))args)`;
      UNDISCH_TAC `ALL(source_compareReady S runtimeVal runtimeEnv omega d Gamma localrho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))`] THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY] THEN MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`runtimeVal:kname->(kname->num)->V`,`cval:kname->(kname->num)->V`;`runtimeEnv:kenv`,`env:kenv`;
      `omega:kname->num`,`phi:kname->num`;`localrho:num->V`,`rho:num->V`;
      `source_core mode`,`r:source_calls`;`env:kenv`,`envT:kenv`;
      `source_classRecOf(source_readClasses(source_passReading q))gens`,`recOf:num->kname option`;
      `source_readClasses(source_passReading q)`,`classes:num list`;`row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`;
      `LENGTH(source_genPrefix g)`,`rp:num`;`levels:klevel list`,`us:klevel list`])
      (fst(strip_forall(concl SOURCE_STORED_RULE_RESULT_GRADED))))SOURCE_STORED_RULE_RESULT_GRADED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[MAP_APPEND;ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
       GSYM(ASSUME `phi=Level_substFn omega(source_recCommonLps(source_passShape q))levels`);
       GSYM(ASSUME `rho=(\i:num. st_empty S)`);GSYM(ASSUME `rhs=rr_rhs rl`);
       GSYM(ASSUME `prefix=MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)omega localrho)(rule_take(LENGTH(source_genPrefix g))args)`);
       GSYM(ASSUME `xs=MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)omega localrho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))`)] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN MATCH_ACCEPT_TAC];
    MP_TAC(SPECL(List.map(vsubst[`runtimeVal:kname->(kname->num)->V`,`cval:kname->(kname->num)->V`;`runtimeEnv:kenv`,`env:kenv`;
      `omega:kname->num`,`phi:kname->num`;`localrho:num->V`,`rho:num->V`;
      `source_core mode`,`r:source_calls`;`env:kenv`,`envT:kenv`;
      `source_classRecOf(source_readClasses(source_passReading q))gens`,`recOf:num->kname option`;
      `source_readClasses(source_passReading q)`,`classes:num list`;`row:constant_val#source_target_major#kexpr list`,`q:constant_val#source_target_major#kexpr list`;
      `LENGTH(source_genPrefix g)`,`rp:num`;`levels:klevel list`,`us:klevel list`])
      (fst(strip_forall(concl SOURCE_STORED_RULE_RESULT_VALUE))))SOURCE_STORED_RULE_RESULT_VALUE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th->LABEL_TAC "runtime_result"(REWRITE_RULE[MAP_APPEND;ASSUME `cv_lparams(FST(row:constant_val#source_target_major#kexpr list))=source_recCommonLps(source_passShape q)`;
       GSYM(ASSUME `phi=Level_substFn omega(source_recCommonLps(source_passShape q))levels`);
       GSYM(ASSUME `rho=(\i:num. st_empty S)`);GSYM(ASSUME `rhs=rr_rhs rl`);
       GSYM(ASSUME `prefix=MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)omega localrho)(rule_take(LENGTH(source_genPrefix g))args)`);
       GSYM(ASSUME `xs=MAP(\a. interp S(runtimeVal)(runtimeEnv)(source_readAt d a)omega localrho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))`)] th))] THEN
    MP_TAC(SPECL(List.map(vsubst[`source_passParams q`,`params:kexpr list`;`source_passTable q`,`tbl:source_nest_ctor_nf list`;
      `source_passClasses q`,`ms:source_target_major list`;`source_passFormers q`,`cvs:constant_val list`])
      (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_GENERATED_GRAPH_EQUATION))))SOURCE_CONTAINER_ACCEPTED_GENERATED_GRAPH_EQUATION) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN USE_THEN "runtime_result" SUBST1_TAC THEN
      REWRITE_TAC[ASSUME `interp S runtimeVal runtimeEnv(source_readAt 0 rhs)phi rho=
       interp S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
        (source_consBlockRecsT find(source_passShape q)0 rows env)(source_readAt 0 rhs)phi rho`] THEN FIRST_ASSUM ACCEPT_TAC]]);;

let source_container_retained_stored_rule_field_result_theorems=["SOURCE_CONTAINER_RETAINED_STORED_RULE_FIELD_RESULT",SOURCE_CONTAINER_RETAINED_STORED_RULE_FIELD_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED STORED RULE FIELD RESULT VERIFIED] %s\n%!" name)source_container_retained_stored_rule_field_result_theorems;;
