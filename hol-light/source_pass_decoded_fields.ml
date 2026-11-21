(* Installed decoded rows supply the concrete generated minor fields.
   The two remaining major arities are explicit operational metadata;
   no per-constructor semantic fit or canonical-reading premise remains. *)
open Con_leche;;
open Source_generated_decoded_record;;
open Source_fitted_generated_fields;;
open Source_ready_rule_frames;;
let SOURCE_READY_MAJOR_PREFIX_BOUNDS = prove
 (`!g c. source_generationReady g ==>
   ALL(\a. source_fvarRange a<=LENGTH(source_genPrefix g) /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_genNumParams g<=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READY_PREFIX_LOWER];ALL_TAC] THEN
  UNDISCH_TAC `source_generationReady g` THEN REWRITE_TAC[SOURCE_GENERATION_READY] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_genNumParams g)
     (source_majorArgs(EL c(source_genClasses g)))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_EL];REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;LE_TRANS]];
    REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJORARGS;ALL]]);;
let SOURCE_PASS_DECODED_FIELD_FIT = prove
 (`!S priorval priorBlocks cval env blocks r fe p isRec q tys g rd k j u xs phi rho prefix np fvs result.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   let x=source_callCtor g rd k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_DECODED_CTOR_RECORD)))SOURCE_PASS_DECODED_CTOR_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
    `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
    `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`;
    `source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;`r:source_calls`;`env:kenv`;
    `source_passShape q`;`tys:kexpr list`;`rd:source_class_read`;`source_genClasses g`;`source_callClass rd k`;
    `(cv:constant_val,nf:num)`;`source_callCtor g rd k j`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `source_consValues prefix rho`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`result:kexpr`;
    `source_majorInd(source_storedClassMajor g rd k)`;`former:constant_val`;`caps:ind_caps`]SOURCE_FITTED_GENERATED_FIELDS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND;GSYM SOURCE_STORED_CLASS_MAJOR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS] THEN
    MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`]SOURCE_READY_MAJOR_PREFIX_BOUNDS) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;
let source_pass_decoded_fields_theorems=[
 "SOURCE_READY_MAJOR_PREFIX_BOUNDS",SOURCE_READY_MAJOR_PREFIX_BOUNDS;
 "SOURCE_PASS_DECODED_FIELD_FIT",SOURCE_PASS_DECODED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS DECODED FIELDS VERIFIED] %s\n%!" name)source_pass_decoded_fields_theorems;;
