(* A historical recursor is recorded by the actual accepted construction,
   its frozen graph data, historical checker services and retained readings.
   The record contains no runtime correctness or reduction callback. *)
open Con_leche;;
open Source_basis_grading;;
open Source_resolution_fields;;
open Source_ctor_retained_names;;
open Recursor_transfer;;
let SOURCE_GENERATED_RECURSOR_HISTORY = new_definition
 `source_generatedRecursorHistory S runtimeVal runtimeEnv name <=>
   ?priorval priorBlocks cval env blocks mode fe p isRec q tys g np incoming gens rows recOf envR nested block find i row history hcalls hpins.
   let rd=source_passReading q in let shape=source_passShape q in
   let next=runtimeVal in let out=runtimeEnv in
   name=cv_name(FST row) /\
   source_checkFullFold hcalls hpins source_fullEmpty history=INR fe /\
   GradedEnvModel S env cval /\
   source_verifiedChecks mode /\
   source_lfpPositiveIndexCoverage blocks /\
   (!psi. source_callsSound S cval env psi(source_core mode)) /\
   (!psi. source_callsSound S(source_graphRecReadings S cval env blocks g rd rows)envR psi(source_core mode)) /\
   GradedTransfer S cval env next out /\
   GradedTransfer S(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)next out /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find shape 0 rows env)runtimeVal runtimeEnv /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\
   source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpSupportedState S env cval blocks /\
   source_lfpShapeCoverage blocks /\
   source_generationReady g /\
   source_genSlots g=source_readSlots(source_passReading q) /\
   source_classRecTysOk(source_core mode)env g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
     incoming(source_readClasses(source_passReading q))=INR gens /\
   source_classRecsRulesOk(source_core mode)env envR g recOf gens(source_readClasses(source_passReading q))=INR rows /\
   source_genRecCheck(source_core mode)env(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows /\
   (!phi prefix. source_goodFields S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi(\i. st_empty S)(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi(\i. st_empty S)g(source_passReading q)prefix) /\
   source_rulesScoped env /\
   source_lfpInjectionCoverage S blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorValueCoverage S cval env blocks /\
   source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_lfpCtorReturnArityCoverage env blocks /\
   source_classesCtors(source_core mode)env shape tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_nthOption rows i=SOME row /\
   find=Env_find env /\
   np=source_bs_nP shape /\
   recOf=source_classRecOf(source_readClasses rd)gens /\
   envR=source_classFeR shape(source_genClasses g)gens(source_readClasses rd)env /\
   source_genNumParams g=source_bs_nP shape /\
   source_genParams g=source_passParams q`;;
let SOURCE_GENERATED_RECURSOR_HISTORY_TRANSFER = prove
 (`!S before beforeEnv after afterEnv name.
   source_generatedRecursorHistory S before beforeEnv name /\
   GradedTransfer S before beforeEnv after afterEnv /\
   source_retainedNames before beforeEnv after afterEnv ==>
   source_generatedRecursorHistory S after afterEnv name`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_generatedRecursorHistory S before beforeEnv name` THEN
  REWRITE_TAC[SOURCE_GENERATED_RECURSOR_HISTORY;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(fun th->let vs,_=strip_exists(concl th) in
    List.fold_right(fun v tac->X_CHOOSE_THEN v tac)vs STRIP_ASSUME_TAC th) THEN
  REWRITE_TAC[SOURCE_GENERATED_RECURSOR_HISTORY;LET_DEF;LET_END_DEF] THEN
  (fun goal->let _,def=strip_forall(concl SOURCE_GENERATED_RECURSOR_HISTORY) in
    let vs,_=strip_exists(rhs def) in
    MAP_EVERY EXISTS_TAC vs goal) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`before:kname->(kname->num)->V`;`beforeEnv:kenv`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`before:kname->(kname->num)->V`;`beforeEnv:kenv`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`before:kname->(kname->num)->V`;`beforeEnv:kenv`] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_generated_recursor_history_theorems=[
 "SOURCE_GENERATED_RECURSOR_HISTORY_TRANSFER",SOURCE_GENERATED_RECURSOR_HISTORY_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED RECURSOR HISTORY VERIFIED] %s\n%!" name)source_generated_recursor_history_theorems;;
