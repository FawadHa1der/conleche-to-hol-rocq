(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_pass_major_levels;;
open Source_anyfuel_prefix;;
open Source_container_generated_record;;
open Source_ctor_inductive_reflect;;
open Source_generated_call_callee;;
open Source_generated_class_bounds;;
open Source_generated_stored_arities;;
open Source_generated_stored_maps;;
open Source_major_arity_run;;
open Source_major_ctor_source;;
open Source_major_index_run;;
open Source_major_pin_run;;
open Source_nest_context;;
open Source_partial_container_parameters;;
open Source_pass_container_retained;;
open Source_pass_generator_former;;
open Source_pass_positive_major_indices;;
open Source_pass_positive_major_parameters;;
open Source_stored_lfp_shape;;

let SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g t np.
   let rd=source_passReading q in let tag=source_callRecursor rd t in
   let D=source_storedClassData blocks g rd tag in let m=source_storedClassMember blocks g rd tag in
   let major=source_getDefault(source_genClasses g)t source_defaultMajor in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   MEM t(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks ==>
   ?cv caps cs. Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
    source_targetCtorsOf(source_flattenEnv(source_passEnv q))(source_majorInd major)=SOME(LENGTH(source_lfpParams D),cs) /\
    source_majorNumParams major=LENGTH(source_lfpParams D) /\
    LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
    source_majorNumIndices major=LENGTH(source_lfpIndices D m) /\
    LENGTH(source_majorLevels major)=LENGTH(cv_lparams cv) /\
    source_getDefault(source_genFormerTys g)t(EBVar 0)=
     source_instantiateLevels(cv_lparams cv)(source_majorLevels major)(cv_type cv)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_passReading q`;`t:num`]SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `t<LENGTH(source_genClasses g)` ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`source_passReading q`;`source_callRecursor(source_passReading q)t`;`np:num`]
    SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpTableShape(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)t))`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE];ALL_TAC] THEN
  (fun goal ->
   let ts=[SOURCE_BLOCK_PASS_CTOR_SOURCE;SOURCE_PASS_CLASSES_ARITY_RUN;SOURCE_PASS_CLASSES_INDEX_RUN;SOURCE_PASS_CLASSES_PIN_RUN] in
   let args=[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
     `env:kenv`;`tys:kexpr list`;`source_genClasses g`] in
   EVERY(List.map(fun th->MP_TAC(SPECL args th) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)ts)goal) THEN
  SUBGOAL_THEN
   `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
      (source_getDefault(source_genClasses g)t source_defaultMajor) /\
    source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)
      (source_getDefault(source_genClasses g)t source_defaultMajor) /\
    source_majorIndexRun(source_passShape q)(source_getDefault(source_genClasses g)t source_defaultMajor) /\
    source_majorPinRun(source_pureKnot mode anyFuel)(source_flattenEnv(source_passEnv q))(source_bs_nP(source_passShape q))
      (source_getDefault(source_genClasses g)t source_defaultMajor)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  (fun goal ->
   let args=[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
     `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
     `source_getDefault(source_genClasses g)t source_defaultMajor`;`np:num`;
     `source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)t)`;
     `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)t)`;
     `cv:constant_val`;`caps:ind_caps`] in
   EVERY(List.map(fun th->MP_TAC(SPECL args th) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];STRIP_TAC])[SOURCE_PASS_POSITIVE_MAJOR_PARAMETER_COUNT;SOURCE_PASS_POSITIVE_MAJOR_INDEX_COUNT])goal) THEN
  MP_TAC(SPECL[`mode:source_mode`;`anyFuel:num`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`np:num`;
    `source_getDefault(source_genClasses g)t source_defaultMajor`;`cv:constant_val`;`caps:ind_caps`]SOURCE_ANYFUEL_PASS_MAJOR_LEVEL_COUNT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`np:num`;
    `g:source_class_gen`;`t:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_GENERATOR_FORMER_INSTANCE) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `?cs. source_targetCtorsOf(source_flattenEnv(source_passEnv q))
    (source_majorInd(source_getDefault(source_genClasses g)t source_defaultMajor))=
    SOME(LENGTH(source_lfpParams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)t))),cs)`
    (X_CHOOSE_TAC `cs:(constant_val#num)list`) THENL
   [MATCH_MP_TAC SOURCE_LFP_EARLIER_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cv:constant_val`;`caps:ind_caps`;
     `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)t)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_PASS_CTOR_LOOKUP_GROWTH];ASM_MESON_TAC[SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT]];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_callee_metadata_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA",SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_callee_metadata_theorems;;
