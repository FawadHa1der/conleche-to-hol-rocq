(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_accepted_decoded_minor_grade;;
open Source_anyfuel_prefix;;
open Source_class_graph;;
open Source_container_decoded_value_record;;
open Source_container_lfp_state;;
open Source_generated_caller_selection;;
open Source_generated_class_bounds;;
open Source_generated_minor_syntax;;
open Source_generated_stored_maps;;
open Source_pass_recursive_order;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_SYNTAX = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix np recOf us rhs.
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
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
   source_classGenRule g recOf us(source_callClass(source_passReading q)k)
    (source_callCtor g(source_passReading q)k j)=SOME rhs ==>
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
    source_bvarBound(source_ordinaryConclusion g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)fvs res)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_MINOR_GRADE)))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_MINOR_GRADE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;`source_pureKnot mode anyFuel`,`r:source_calls`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD))))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(source_callCtor g(source_passReading q)k j)
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`(cv:constant_val,nf:num)`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`source_passReading q`;
    `source_genClasses g`;`k:num`;`j:num`;`(cv:constant_val,nf:num)`;`source_callCtor g(source_passReading q)k j`;
    `g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`rhs:kexpr`;`ty:kexpr`]
    SOURCE_GENERATED_RECURSIVE_MINOR_SYNTAX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_PASS_GENERATED_RECURSIVE_ORDERED];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `res:kexpr`
    (X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_accepted_decoded_syntax_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_SYNTAX",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_SYNTAX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_accepted_decoded_syntax_theorems;;
