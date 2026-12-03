(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_core_decoded_conclusion;;
open Source_anyfuel_prefix;;
open Source_class_graph;;
open Source_container_lfp_state;;
open Source_generated_class_bounds;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CONCLUSION = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix np fvs result s.
   let major=source_storedClassMajor g (source_passReading q) k in let D=source_storedClassData blocks g (source_passReading q) k in
   let x=source_callCtor g (source_passReading q) k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_pureKnot mode anyFuel)env(source_passShape q)tys (source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorValueCoverage S cval env blocks /\
   source_classDecoded S(LENGTH(source_readClasses (source_passReading q)))(source_storedClassData blocks g (source_passReading q))
    (source_storedClassLevels blocks g (source_passReading q) phi)(source_storedClassParams S cval env phi rho prefix g (source_passReading q))
    (source_storedClassMember blocks g (source_passReading q))u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses (source_passReading q)))(source_storedClassData blocks g (source_passReading q))
    (source_storedClassLevels blocks g (source_passReading q) phi)(source_storedClassParams S cval env phi rho prefix g (source_passReading q))
    (source_storedClassMember blocks g (source_passReading q))) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])(source_callClass (source_passReading q) k)=SOME s /\
   ~(source_lfpIndexLevel D(source_storedClassLevels blocks g (source_passReading q) phi k)(source_storedClassMember blocks g (source_passReading q) k)=0) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (source_ordinaryConclusion g(source_callClass (source_passReading q) k)x fvs result))phi(source_consValues(APPEND prefix xs)rho)=
   source_generatedBound S(source_storedClassData blocks g (source_passReading q))(source_storedClassMember blocks g (source_passReading q))g (source_passReading q) prefix u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CONCLUSION))))SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CONCLUSION) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
let source_anyfuel_container_accepted_decoded_conclusion_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CONCLUSION",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_DECODED_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_accepted_decoded_conclusion_theorems;;
