(* Actual decoded constructor checks construct the complete sequential IH
   spine for the concrete graph restriction. The graph kit, whose final
   induction clause is still separate, is the sole graph contract here. *)
open Con_leche;;
open Source_container_graph_ih;;
open Source_fitted_graph_arguments;;

let SOURCE_CONTAINER_ACCEPTED_FITTED_GRAPH_IHS = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix recK stream gens us rhs.
   let step=source_generatedStep S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho g(source_passReading q)prefix in
   let graph=source_fittedGraphArguments S cval env blocks phi rho g(source_passReading q)prefix(k,(j,xs)) in
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_core mode)env g recK(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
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
   source_classGenRule g (source_classRecOf(source_readClasses(source_passReading q))gens) us(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs /\
   source_fittedGraphKit S cval env blocks phi rho g(source_passReading q)prefix ==>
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
     (source_generatedIHValues S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho prefix xs graph g(source_passReading q)k j)`, 
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;
    `u:V`,`z:V`;`k:num`,`c:num`;`xs:V list`,`fields:V list`])
    (fst(strip_forall(concl SOURCE_FITTED_GRAPH_ARGUMENTS_TYPED))))SOURCE_FITTED_GRAPH_ARGUMENTS_TYPED) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_fittedGraphArguments S cval env blocks phi rho g(source_passReading q)prefix(k,(j,xs))`,`graph:V`;
    `source_generatedStep S cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho g(source_passReading q)prefix`,`step:(num#num#V list)->V->V`])
    (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_GRAPH_IH_SPINE))))SOURCE_CONTAINER_ACCEPTED_GRAPH_IH_SPINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_ACCEPT_TAC]);;

let source_container_accepted_fitted_graph_ihs_theorems=["SOURCE_CONTAINER_ACCEPTED_FITTED_GRAPH_IHS",SOURCE_CONTAINER_ACCEPTED_FITTED_GRAPH_IHS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED FITTED GRAPH IHS VERIFIED] %s\n%!" name)source_container_accepted_fitted_graph_ihs_theorems;;
