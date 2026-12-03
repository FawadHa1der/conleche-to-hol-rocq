(* Every decoded accepted caller recovers its exact checked minor support
   and recursive callee metadata. No recursive argument inhabitant is used. *)
open Con_leche;;
open Source_container_accepted_decoded_minor_support;;
open Source_container_generated_callee_input_metadata;;
open Source_container_accepted_decoded_call;;
open Source_class_graph;;
open Source_generated_caller_selection;;
open Source_block_telescope;;
open Source_generated_class_bounds;;
open Source_container_decoded_value_record;;
open Source_generated_stored_maps;;
let SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_INPUTS = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix recK stream gens us rhs
     ty fvs res ws l vs indices.
   let x=source_callCtor g(source_passReading q)k j in
   let row=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND row) in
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
   source_minorTy g(source_callClass(source_passReading q)k)x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\ l<LENGTH(source_ihRows x) /\
   source_ihParts g t(SND(SND row))(source_getDefault ws(FST row)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) ==>
   source_constsResolve env(source_readAt 0 ty) /\
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor) /\
   ?s ifvs major name. source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
    source_genMajor g t(LENGTH(source_genPrefix g))=SOME(ifvs,major) /\
    source_classRecOf(source_readClasses(source_passReading q))gens t=SOME name`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve env(source_readAt 0 ty)` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`source_bs_nP(source_passShape q)`,`np:num`;
      `stream:constant_val list`,`incoming:constant_val list`])
      (fst(strip_forall(concl SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT))))SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[injectivity "option"]];ALL_TAC] THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;`source_core mode`,`r:source_calls`;
    `source_bs_nP(source_passShape q)`,`np:num`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD))))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(cv:constant_val,nf:num)
    (source_majorCtors(source_getDefault(source_genClasses g)(source_callClass(source_passReading q)k)source_defaultMajor))`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_callCtor g(source_passReading q)k j)
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`(cv:constant_val,nf:num)`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL(List.map(vsubst[`source_callClass(source_passReading q)k`,`c:num`;
    `source_callCtor g(source_passReading q)k j`,`x:source_class_ctor`;
    `q:source_block_pass`,`pass:source_block_pass`;`(cv:constant_val,nf:num)`,`ca:constant_val#num`])
    (fst(strip_forall(concl SOURCE_CONTAINER_GENERATED_CALLEE_INPUT_METADATA))))SOURCE_CONTAINER_GENERATED_CALLEE_INPUT_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN(MATCH_ACCEPT_TAC o REWRITE_RULE[ASSUME `source_genSlots g=source_readSlots(source_passReading q)`])]);;
let source_container_accepted_decoded_named_inputs_theorems=["SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_INPUTS",SOURCE_CONTAINER_ACCEPTED_DECODED_NAMED_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED DECODED NAMED INPUTS VERIFIED] %s\n%!" name)source_container_accepted_decoded_named_inputs_theorems;;
