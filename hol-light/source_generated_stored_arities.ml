(* Resolve both generated major arities at the concrete chosen carrier
   record, solely from accepted operations and installed stored coverage. *)
open Con_leche;;
open Source_generated_stored_record;;
open Source_pass_major_parameters;;
open Source_pass_major_levels;;
let SOURCE_PASS_GENERATED_STORED_ARITIES = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g rd k np.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\ source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks ==>
   LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`np:num`]SOURCE_PASS_GENERATED_STORED_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpTableShape(source_storedClassData blocks g rd k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_ARITY_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_PIN_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)(source_storedClassMajor g rd k) /\
    source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)(source_storedClassMajor g rd k) /\
    source_majorPinRun(source_core mode)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))(source_storedClassMajor g rd k)`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`;`source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_MAJOR_PARAMETER_COUNT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`mode:source_mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`np:num`;
    `source_storedClassMajor g rd k`;`cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_MAJOR_LEVEL_COUNT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_generated_stored_arities_theorems=["SOURCE_PASS_GENERATED_STORED_ARITIES",SOURCE_PASS_GENERATED_STORED_ARITIES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED STORED ARITIES VERIFIED] %s\n%!" name)source_generated_stored_arities_theorems;;
