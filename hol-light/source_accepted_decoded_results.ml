(* The accepted reading supplies the actual class bound; no separate
   class-selection witness is needed for decoded generated return values. *)
open Con_leche;;
open Source_generated_class_bounds;;
open Source_core_decoded_results;;
let SOURCE_ACCEPTED_DECODED_RESULTS = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g k j u xs phi rho prefix np fvs result.
   let major=source_storedClassMajor g (source_passReading q) k in let D=source_storedClassData blocks g (source_passReading q) k in
   let x=source_callCtor g (source_passReading q) k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_core mode)env(source_passShape q)tys (source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses (source_passReading q)))(source_storedClassData blocks g (source_passReading q))
    (source_storedClassLevels blocks g (source_passReading q) phi)(source_storedClassParams S cval env phi rho prefix g (source_passReading q))
    (source_storedClassMember blocks g (source_passReading q))u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses (source_passReading q)))(source_storedClassData blocks g (source_passReading q))
    (source_storedClassLevels blocks g (source_passReading q) phi)(source_storedClassParams S cval env phi rho prefix g (source_passReading q))
    (source_storedClassMember blocks g (source_passReading q))) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)a)phi
    (source_consValues xs(source_consValues prefix rho)))
    (source_drop(source_majorNumParams major)(getAppArgs result))=
   source_classResultValues S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))k j xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`])
    (fst(strip_forall(concl SOURCE_CORE_DECODED_RESULTS))))SOURCE_CORE_DECODED_RESULTS) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
let source_accepted_decoded_results_theorems=["SOURCE_ACCEPTED_DECODED_RESULTS",SOURCE_ACCEPTED_DECODED_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED DECODED RESULTS VERIFIED] %s\n%!" name)source_accepted_decoded_results_theorems;;
