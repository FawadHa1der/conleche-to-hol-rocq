(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_class_bound;;
open Source_anyfuel_prefix;;
open Source_class_union;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_fitted_class_union;;
open Source_generated_class_bounds;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g np phi rho prefix u.
   SetTheory S /\ env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_lfpPositiveIndexCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))
    (source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))) ==>
   st_mem S(source_generatedBound S(source_storedClassData blocks g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix u)
    (st_typeU S(Level_eval phi(source_genElim g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S u(source_classUnion S(LENGTH(source_readClasses(source_passReading q)))
    (source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q)))` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_MEM];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLASS_UNION_VALUES] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpParamSat S(source_storedClassData blocks g(source_passReading q)k)
    (source_storedClassLevels blocks g(source_passReading q)phi k)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q)k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FITTED_CLASS_UNION_TAG];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_ACCEPTED_CLASS_BOUND)))SOURCE_ANYFUEL_CONTAINER_ACCEPTED_CLASS_BOUND) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_anyfuel_container_graph_bound_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GENERATED_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_graph_bound_theorems;;
