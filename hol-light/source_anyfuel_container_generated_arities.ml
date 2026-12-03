(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_pass_major_levels;;
open Source_anyfuel_prefix;;
open Source_container_generated_record;;
open Source_generated_stored_maps;;
open Source_generated_stored_record;;
open Source_major_arity_run;;
open Source_major_ctor_source;;
open Source_major_pin_run;;
open Source_nest_context;;
open Source_pass_major_parameters;;
open Source_pass_positive_major_parameters;;
open Source_stored_lfp_shape;;

let SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g rd k np.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks ==>
   LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`np:num`]SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpTableShape(source_storedClassData blocks g rd k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_ARITY_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_PIN_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)(source_storedClassMajor g rd k) /\
    source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)(source_storedClassMajor g rd k) /\
    source_majorPinRun(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))(source_storedClassMajor g rd k)`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`;`source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_POSITIVE_MAJOR_PARAMETER_COUNT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`mode:source_mode`;`anyFuel:num`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`np:num`;
    `source_storedClassMajor g rd k`;`cv:constant_val`;`caps:ind_caps`]SOURCE_ANYFUEL_PASS_MAJOR_LEVEL_COUNT) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_generated_arities_theorems=[
 "SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES",SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_generated_arities_theorems;;
