(* The actual checked recursor signature resolves every selected decoded
   minor, including all of its recursive telescope and index readings. *)
open Con_leche;;
open Source_generated_class_bounds;;
open Source_container_decoded_value_record;;
open Source_generated_caller_selection;;
open Source_generated_minor_support;;
open Source_checked_prefix_support;;
open Source_generated_callee_selection;;
open Source_pass_recursive_order;;
open Source_class_fields;;
open Source_class_graph;;
open Source_nest_context;;
open Source_generated_stored_maps;;
let SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT = prove
 (`!S priorval priorBlocks cval env blocks current mode fe p isRec q tys g k j u xs phi rho prefix np recK incoming gens.
   source_classRecTysOk(source_core mode)env g recK(source_bs_recs(source_passShape q))incoming
    (source_readClasses(source_passReading q))=INR gens /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_core mode)env(source_passShape q)tys(source_passReading q)(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses(source_passReading q)))(source_storedClassData blocks g(source_passReading q))
    (source_storedClassLevels blocks g(source_passReading q)phi)(source_storedClassParams S cval env phi rho prefix g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))u(k,(j,xs)) /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   ?ty. source_minorTy g(source_callClass(source_passReading q)k)(source_callCtor g(source_passReading q)k j)(LENGTH(source_genPrefix g))=SOME ty /\
    source_constsResolve env(source_readAt 0 ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_DECODED;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`source_passReading q`,`rd:source_class_read`;`source_core mode`,`r:source_calls`])
    (fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD))))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(source_callCtor g(source_passReading q)k j)
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`(cv:constant_val,nf:num)`] THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERAL_CTOR_KEYS THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`source_genClasses g`;`tys:kexpr list`;`source_passReading q`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_keyFunctional(\x. cv_name(source_ctorVal x))
    (source_getDefault(source_genCtors g)(source_callClass(source_passReading q)k)[])` ASSUME_TAC THENL
   [SUBGOAL_THEN `LENGTH(source_genCtors g)=LENGTH(source_genClasses g)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CLASSES_CTORS_LENGTH];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses(source_passReading q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_GENERATED_RECURSOR_COUNT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_readFields 0(source_genPrefix g))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_RECURSORS_PREFIX_SUPPORT THEN
    MAP_EVERY EXISTS_TAC[`source_bs_recs(source_passShape q)`;`source_core mode`;`recK:num`;`incoming:constant_val list`;
      `source_readClasses(source_passReading q)`;`gens:constant_val list`;`k:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATED_CTOR_MINOR_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`source_core mode`;`source_passShape q`;`tys:kexpr list`;`source_genClasses g`;`j:num`;`(cv:constant_val,nf:num)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_PASS_GENERATED_RECURSIVE_ORDERED]);;
let source_container_accepted_decoded_minor_support_theorems=["SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT",SOURCE_CONTAINER_ACCEPTED_DECODED_MINOR_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED DECODED MINOR SUPPORT VERIFIED] %s\n%!" name)source_container_accepted_decoded_minor_support_theorems;;
