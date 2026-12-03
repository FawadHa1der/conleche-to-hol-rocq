(* The actual ordered generated IH list agrees with the concrete graph
   restriction. Its sequential prefix premises come from the checked
   graph spine rather than from recursive named-value assumptions. *)
open Con_leche;;
open Source_container_accepted_decoded_graph_hypothesis;;
open Source_container_accepted_fitted_graph_ihs;;
open Source_fitted_ih_prefix;;
open Source_generated_call_data;;
open Source_generated_ih_spine;;
open Source_member_holes;;
open Source_nest_context;;
let SOURCE_CONTAINER_ACCEPTED_NAMED_IH_VALUES = prove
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
    gens(source_readClasses(source_passReading q))=INR rows ==>
   ?ty fvs res ws ihs.
    source_minorTy g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)(LENGTH(source_genPrefix g))=SOME ty /\
    source_gradedTy S cval env phi(source_consValues prefix rho)(source_readAt(LENGTH(source_genPrefix g))ty) /\
    source_openPisAtFvars(source_ctorNumFields(source_callCtor g(source_passReading q)k j))(source_ctorDeclared(source_callCtor g(source_passReading q)k j))(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked(source_callCtor g(source_passReading q)k j))=SOME ws /\
    source_optionMapM(source_ihType g(source_callCtor g(source_passReading q)k j)(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j))))=SOME ihs /\
    (!l. l<LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j)) ==> source_callRowReady g(source_callCtor g(source_passReading q)k j)fvs ws l) /\
    source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
    source_fvarRange(source_ordinaryConclusion g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j) /\
    source_bvarBound(source_ordinaryConclusion g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)fvs res)=0 /\
    st_mem S(source_generatedMinorValue S g(source_passReading q)prefix k j)
     (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues prefix rho)) /\
    source_spineFit S cval env phi(source_consValues prefix rho)
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))xs /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix xs)rho)
     (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields(source_callCtor g(source_passReading q)k j))ihs)
     (source_generatedIHValues S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho prefix xs graph g(source_passReading q)k j) /\
    MAP(\row. source_namedCallHypothesis S(source_graphRecReadings S cval env blocks g(source_passReading q)rows)
      (source_consBlockRecsT find(source_passShape q)0 rows env)phi rho prefix xs
      (source_callRow g(source_passReading q)(source_callCtor g(source_passReading q)k j)fvs ws row)
      (source_ruleCalleeName(source_classRecOf(source_readClasses(source_passReading q))gens)(FST(SND row)))
      (MAP LParam(source_recCommonLps(source_passShape q))))
     (source_ihRows(source_callCtor g(source_passReading q)k j))=
    source_generatedIHValues S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))
      (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))
      rho prefix xs graph g(source_passReading q)k j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_blockK(source_passShape q)`,`recK:num`;
      `MAP LParam(source_recCommonLps(source_passShape q))`,`us:klevel list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_FITTED_GRAPH_IHS))))SOURCE_CONTAINER_ACCEPTED_FITTED_GRAPH_IHS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
  EVERY(List.init 12(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC])) THEN
  SUBGOAL_THEN `source_callData g(source_passReading q)k j=
    MAP(source_callRow g(source_passReading q)(source_callCtor g(source_passReading q)k j)fvs ws)
      (source_ihRows(source_callCtor g(source_passReading q)k j))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_DATA_ROWS THEN EXISTS_TAC `res:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GENERATED_IH_VALUES] THEN
  ONCE_REWRITE_TAC[ASSUME `source_callData g(source_passReading q)k j=
    MAP(source_callRow g(source_passReading q)(source_callCtor g(source_passReading q)k j)fvs ws)
      (source_ihRows(source_callCtor g(source_passReading q)k j))`] THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `row:num#num#num` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `?l. l<LENGTH(source_ihRows(source_callCtor g(source_passReading q)k j)) /\
    row=source_getDefault(source_ihRows(source_callCtor g(source_passReading q)k j))l(0,(0,0))`
    (X_CHOOSE_THEN `l:num`(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `MEM(row:num#num#num)(source_ihRows(source_callCtor g(source_passReading q)k j))` THEN
    REWRITE_TAC[MEM_EXISTS_EL] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `l:num` THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT];ALL_TAC] THEN
  SUBGOAL_THEN `source_callRowReady g(source_callCtor g(source_passReading q)k j)fvs ws l` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ASSUME `source_callRowReady g(source_callCtor g(source_passReading q)k j)fvs ws l`) THEN
  REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list` ASSUME_TAC))ASSUME_TAC) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_take l(source_generatedIHValues S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))
      (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho prefix xs
      (source_fittedGraphArguments S cval env blocks phi rho g(source_passReading q)prefix(k,(j,xs)))g(source_passReading q)k j)`,`prior:V list`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_GRAPH_HYPOTHESIS))))SOURCE_CONTAINER_ACCEPTED_DECODED_GRAPH_HYPOTHESIS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND] THEN MATCH_MP_TAC SOURCE_SPINE_FIT_TAKE THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_container_accepted_named_ih_values_theorems=["SOURCE_CONTAINER_ACCEPTED_NAMED_IH_VALUES",SOURCE_CONTAINER_ACCEPTED_NAMED_IH_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED NAMED IH VALUES VERIFIED] %s\n%!" name)source_container_accepted_named_ih_values_theorems;;
