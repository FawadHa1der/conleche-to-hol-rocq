(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_generated_arities;;
open Source_anyfuel_prefix;;
open Source_class_graph;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_fitted_decoded_fields;;
open Source_generated_class_bounds;;
open Source_generated_stored_arities;;
open Source_generated_stored_maps;;
open Source_stored_lfp_state;;
open Source_stored_parameter_frame_fit;;

let SOURCE_ANYFUEL_PASS_CONTAINER_DECODED_PARAMETER_FIT = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g k j u xs phi rho prefix np.
   let rd=source_passReading q in let D=source_storedClassData blocks g rd k in
   let major=source_storedClassMajor g rd k in
   SetTheory S /\ env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (source_storedClassLevels blocks g rd phi k)(\i. st_empty S)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
     (source_majorArgs major))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_callClass(source_passReading q)k<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_CALL_CLASS_BOUND THEN MAP_EVERY EXISTS_TAC
     [`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`env:kenv`;`tys:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`mode:source_mode`;`anyFuel:num`;`fe:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;`g:source_class_gen`;
    `source_passReading q`;`k:num`;`np:num`]SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`source_passReading q`;`k:num`;`np:num`]SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpParamSat S(source_storedClassData blocks g(source_passReading q)k)
    (source_storedClassLevels blocks g(source_passReading q)phi k)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q)k)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses(source_passReading q))`;
      `source_storedClassData blocks g(source_passReading q)`;`source_storedClassLevels blocks g(source_passReading q)phi`;
      `source_storedClassParams S cval env phi rho prefix g(source_passReading q)`;
      `source_storedClassMember blocks g(source_passReading q)`;`u:V`;`k:num`;`j:num`;`xs:V list`]
       SOURCE_FITTED_DECODED_PARAMETERS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_PARAMETER_FRAME_FIT THEN MAP_EVERY EXISTS_TAC
   [`env:kenv`;`source_storedClassMember blocks g(source_passReading q)k`;
    `source_majorInd(source_storedClassMajor g(source_passReading q)k)`;`cv:constant_val`;`caps:ind_caps`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP;GSYM SOURCE_STORED_CLASS_PARAMS] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let source_anyfuel_container_decoded_parameters_theorems=[
 "SOURCE_ANYFUEL_PASS_CONTAINER_DECODED_PARAMETER_FIT",SOURCE_ANYFUEL_PASS_CONTAINER_DECODED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_decoded_parameters_theorems;;
