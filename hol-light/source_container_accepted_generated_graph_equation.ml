(* The actual generated RHS is the computation of the constructed graph
   recursor on the decoded constructor, under its explicit graph kit. *)
open Con_leche;;
open Source_container_accepted_generated_rule_value;;
open Source_fitted_graph_contract;;
open Source_fitted_graph_arguments;;
let SOURCE_CONTAINER_ACCEPTED_GENERATED_GRAPH_EQUATION = prove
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
   source_fittedGraphAt S cval env blocks phi rho g(source_passReading q)prefix u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_VALUE)))SOURCE_CONTAINER_ACCEPTED_GENERATED_RULE_VALUE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;`u:V`,`z:V`;
      `(k:num,(j:num,xs:V list))`,`e:num#num#V list`])
    (fst(strip_forall(concl SOURCE_FITTED_GRAPH_AT_EQUATION))))SOURCE_FITTED_GRAPH_AT_EQUATION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_FITTED_GRAPH_ARGUMENTS)] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o SYM)]);;
let source_container_accepted_generated_graph_equation_theorems=["SOURCE_CONTAINER_ACCEPTED_GENERATED_GRAPH_EQUATION",SOURCE_CONTAINER_ACCEPTED_GENERATED_GRAPH_EQUATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED GENERATED GRAPH EQUATION VERIFIED] %s\n%!" name)source_container_accepted_generated_graph_equation_theorems;;
