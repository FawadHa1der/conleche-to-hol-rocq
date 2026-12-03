(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_accepted_decoded_call;;
open Source_anyfuel_container_accepted_decoded_fields;;
open Source_anyfuel_container_accepted_decoded_minor;;
open Source_anyfuel_container_graph_bound;;
open Source_anyfuel_prefix;;
open Source_container_lfp_state;;
open Source_fitted_graph_parts;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_IH_SPINE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix recK stream gens us rhs graph step.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)env g recK(source_bs_recs(source_passShape q))stream(source_readClasses(source_passReading q))=INR gens /\
   source_genNumParams g=source_bs_nP(source_passShape q) /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))) /\
   env=source_consBlockCtors (source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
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
   source_fittedCallGraphArgs S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))cval env phi(source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q)))rho
    (source_callData g(source_passReading q))prefix(Level_eval phi(source_genElim g))(source_generatedBound S(source_storedClassData blocks g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix)step k j xs graph ==>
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CALL)))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_MINOR_MEMBER))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_MINOR_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mty:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `mty:kexpr=ty` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;`res:kexpr`,`result:kexpr`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_FIELD_FIT))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_FIELD_FIT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `!v. st_mem S v(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))) ==>
    st_mem S((source_generatedBound S(source_storedClassData blocks g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix)v)(st_typeU S(Level_eval phi(source_genElim g)))` ASSUME_TAC THENL
   [X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;`v:V`,`u:V`])
      (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND))))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
  EVERY(List.init 11(fun _->CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[];ALL_TAC])) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `LENGTH(source_readClasses(source_passReading q))`,`count:num`;
    `source_storedClassData blocks g(source_passReading q)`,`data:num->source_lfp_datum`;
    `source_storedClassLevels blocks g(source_passReading q)phi`,`levels:num->kname->num`;
    `source_storedClassParams S cval env phi rho prefix g(source_passReading q)`,`params:num->num->V`;
    `source_storedClassMember blocks g(source_passReading q)`,`member:num->num`;
    `source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassMember blocks g(source_passReading q))`,`tup:num->V list->V`;
    `xs:V list`,`fields:V list`;`Level_eval phi(source_genElim g)`,`out:num`;
    `source_generatedBound S(source_storedClassData blocks g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix`,`bound:V->V`;
    `source_passReading q`,`rd:source_class_read`;`k:num`,`c:num`;
    `source_callCtor g(source_passReading q)k j`,`x:source_class_ctor`;`res:kexpr`,`rest:kexpr`])
    (fst(strip_forall(concl SOURCE_FITTED_GRAPH_IH_PARTS))))SOURCE_FITTED_GRAPH_IH_PARTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC[`l:num`;`prior:V list`;`vs:kexpr list`;`indices:kexpr list`;`args:V list`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`l:num`;`prior:V list`;`vs:kexpr list`;`indices:kexpr list`;`args:V list`]) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[]];ASM_MESON_TAC[]]);;
let source_anyfuel_container_graph_ih_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_IH_SPINE",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_IH_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_graph_ih_theorems;;
