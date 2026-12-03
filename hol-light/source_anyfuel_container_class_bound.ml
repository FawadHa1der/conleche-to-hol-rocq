(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_class_metadata;;
open Source_anyfuel_prefix;;
open Source_class_union;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_generated_bound;;
open Source_generated_call_data;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_generation_ready;;
open Source_hole_spines;;
open Source_nest_context;;
open Source_positive_generated_bound;;
open Source_selected_motive_run;;
open Source_stored_lfp_state;;
open Source_stored_motive_bound;;
open Source_stored_positive_indices;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_CLASS_BOUND = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k np phi rho prefix indices v.
   let rd=source_passReading q in let tag=k in let t=source_callClass rd k in
   let D=source_storedClassData blocks g rd tag in let m=source_storedClassMember blocks g rd tag in
   let major=source_getDefault(source_genClasses g)t source_defaultMajor in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   k<LENGTH(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   SetTheory S /\ source_lfpPositiveIndexCoverage blocks /\ source_generationReady g /\
   source_genSlots g=source_readSlots rd /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_lfpParamSat S D(source_storedClassLevels blocks g rd phi k)(source_storedClassParams S cval env phi rho prefix g rd k) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_storedClassLevels blocks g rd phi k)
    (source_storedClassParams S cval env phi rho prefix g rd k)(source_lfpIndices D m)indices /\
   st_mem S v(st_app S(source_classCarrier S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember blocks g rd)k)
    (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)(source_storedClassMember blocks g rd)k indices)) ==>
   st_mem S(source_generatedBound S(source_storedClassData blocks g rd)(source_storedClassMember blocks g rd)g rd prefix
    (c_unionTagged(st_core S)k
     (source_classPoint S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)(source_storedClassMember blocks g rd)k indices)v))
    (st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_SELECTED_CLASS_METADATA)))SOURCE_ANYFUEL_CONTAINER_SELECTED_CLASS_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_callClass(source_passReading q)k<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=
    SOME(source_majorInd(source_storedClassMajor g(source_passReading q)k))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
      `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
      `g:source_class_gen`;`source_passReading q`;`k:num`;`np:num`]SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpStoredRecords S env cval blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_STORED_CLASS_MAJOR]) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`source_passReading q`;`k:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_NAMED_CLASS_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `MEM(source_callClass(source_passReading q)k)(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_CLASS;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `g:source_class_gen`;`source_callClass(source_passReading q)k`]SOURCE_PASS_SELECTED_MOTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `slot:num`) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass(source_passReading q)k`;`slot:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_READY_SELECTED_MAJOR_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_TAC `major:kexpr`)) THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)`;
    `source_storedClassLevels blocks g(source_passReading q)phi`;`source_storedClassMember blocks g(source_passReading q)`;
    `g:source_class_gen`;`source_passReading q`;`prefix:V list`;`k:num`;`indices:V list`;`v:V`]SOURCE_GENERATED_BOUND_POSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;SOURCE_LFP_POSITIVE_INDICES];
      ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH]];ALL_TAC] THEN REWRITE_TAC[GSYM(ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`)] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_passReading q`;`k:num`;`slot:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_GENERATED_MOTIVE_VALUE_READING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_GENERATION_READY];ALL_TAC] THEN REWRITE_TAC[GSYM(ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`)] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_callClass(source_passReading q)k`,`c:num`;
    `source_storedClassData blocks g(source_passReading q)k`,`D:source_lfp_datum`;
    `source_storedClassMember blocks g(source_passReading q)k`,`m:num`])
    (fst(strip_forall(concl SOURCE_STORED_MOTIVE_BOUND))))SOURCE_STORED_MOTIVE_BOUND) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR;
    SOURCE_CLASS_CARRIER;SOURCE_CLASS_POINT]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let source_anyfuel_container_class_bound_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_CLASS_BOUND",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_CLASS_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_class_bound_theorems;;
