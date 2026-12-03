(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_callee_metadata;;
open Source_anyfuel_prefix;;
open Source_generated_call_callee;;
open Source_generated_callee_selection;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_nest_context;;
open Source_pass_major_openers;;

let SOURCE_ANYFUEL_FITTED_EXECUTED_CALLEE_METADATA = prove
 (`!S priorval blocks next genEnv current mode anyFuel fe inputShape isRec pass tys g rd np recK stream gens targetClass name c major.
   genEnv=source_consBlockCtors np(source_passCtors pass)(source_flattenEnv(source_passEnv pass)) /\
   rd=source_passReading pass /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpNames current=source_memberNames(source_passShape pass) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe inputShape isRec=INR pass /\
   source_nameNodup(source_memberNames inputShape) /\ source_blockLevelParams inputShape /\
   source_classesNfs(source_pureKnot mode anyFuel)genEnv(source_passShape pass)tys(source_passTable pass)(source_passClasses pass)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy genEnv(source_passFormers pass))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S genEnv next(APPEND blocks[current]) /\
   source_lfpShapeCoverage(APPEND blocks[current]) /\
   source_classRecTysOk(source_pureKnot mode anyFuel)genEnv g recK(source_bs_recs(source_passShape pass))stream(source_readClasses rd)=INR gens /\
   source_classRecOf(source_readClasses rd)gens targetClass=SOME name /\
   c=source_callRecursor rd targetClass /\
   major=source_getDefault(source_genClasses g)targetClass source_defaultMajor ==>
   MEM targetClass(source_readClasses rd) /\ c<LENGTH(source_readClasses rd) /\
   targetClass<LENGTH(source_genClasses g) /\ source_callClass rd c=targetClass /\
   major=source_storedClassMajor g rd c /\ MEM major(source_genClasses g) /\
   source_majorOpeners major=source_passParams pass /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(gens:constant_val list)=LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
     (SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`inputShape:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
      `genEnv:kenv`;`g:source_class_gen`;`recK:num`;`stream:constant_val list`;`gens:constant_val list`]
       SOURCE_PASS_GENERATED_RECURSOR_COUNT)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `MEM targetClass(source_readClasses rd)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_readClasses rd`;`gens:constant_val list`;`targetClass:num`;`name:kname`]SOURCE_CLASS_REC_OF_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `LENGTH(gens:constant_val list)=LENGTH(source_readClasses rd)`;LE_REFL];FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`rd:source_class_read`;`targetClass:num`]SOURCE_CALL_RECURSOR_CLASS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `c=source_callRecursor rd targetClass`)] THEN STRIP_TAC] THEN
  MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading pass`)]
   (SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`inputShape:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `genEnv:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(MP_TAC o SPEC `targetClass:num` o REWRITE_RULE[GSYM ALL_MEM])] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `major=source_storedClassMajor g rd c` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;ASSUME `source_callClass rd c=targetClass`;
     GSYM(ASSUME `major=source_getDefault(source_genClasses g)targetClass source_defaultMajor`)];ALL_TAC] THEN
  SUBGOAL_THEN `MEM major(source_genClasses g)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `major=source_getDefault(source_genClasses g)targetClass source_defaultMajor`;
     SOURCE_GET_DEFAULT;ASSUME `targetClass<LENGTH(source_genClasses g)`] THEN
    MP_TAC(ASSUME `targetClass<LENGTH(source_genClasses g)`) THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`inputShape:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `genEnv:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_OPENERS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(MP_TAC o SPEC `major:source_target_major` o REWRITE_RULE[GSYM ALL_MEM] o CONJUNCT1)] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;GSYM(ASSUME `rd=source_passReading pass`);
   GSYM(ASSUME `c=source_callRecursor rd targetClass`);
   GSYM(ASSUME `major=source_getDefault(source_genClasses g)targetClass source_defaultMajor`)]
   (SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `next:kname->(kname->num)->V`;`genEnv:kenv`;`APPEND(blocks:source_lfp_datum list)[current]`;`current:source_lfp_datum`;
    `mode:source_mode`;`anyFuel:num`;`fe:source_full_env`;`inputShape:source_block_shape`;`isRec:bool`;`pass:source_block_pass`;
    `tys:kexpr list`;`g:source_class_gen`;`targetClass:num`;`np:num`]SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;REFL_TAC];
   DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_fitted_executed_callee_metadata_theorems=[
 "SOURCE_ANYFUEL_FITTED_EXECUTED_CALLEE_METADATA",SOURCE_ANYFUEL_FITTED_EXECUTED_CALLEE_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_fitted_executed_callee_metadata_theorems;;
