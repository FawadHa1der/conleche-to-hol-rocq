(* The actual accepted concrete checker and installed records supply every
   generated constructor field fit. Backing records, syntax, parameter
   fits, carrier fields, and both major arities are derived internally. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_container_generated_arities;;
open Source_container_decoded_fields;;

let SOURCE_CONTAINER_CORE_DECODED_FIELD_FIT = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g rd k j u xs phi rho prefix np fvs result.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   let x=source_callCtor g rd k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_core mode)env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_CONTAINER_GENERATED_STORED_ARITIES)))SOURCE_PASS_CONTAINER_GENERATED_STORED_ARITIES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [`source_core mode`,`r:source_calls`]
    (SPECL(fst(strip_forall(concl SOURCE_CONTAINER_DECODED_FIELD_FIT)))SOURCE_CONTAINER_DECODED_FIELD_FIT)) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
let source_container_core_decoded_fields_theorems=["SOURCE_CONTAINER_CORE_DECODED_FIELD_FIT",SOURCE_CONTAINER_CORE_DECODED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CORE DECODED FIELDS VERIFIED] %s\n%!" name)source_container_core_decoded_fields_theorems;;
