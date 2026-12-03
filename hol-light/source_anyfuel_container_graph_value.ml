(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_recursor_input;;
open Source_anyfuel_prefix;;
open Source_checked_prefix_grading;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_fitted_graph_contract;;
open Source_generated_class_bounds;;
open Source_graph_recursor_value;;
open Source_recursor_value;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_RECURSOR_VALUE = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g c np phi rho slot fvs major ty.
   let rd=source_passReading q in let tag=source_callRecursor rd c in
   let data=source_storedClassData blocks g rd in
   let levels=source_storedClassLevels blocks g rd phi in
   let params=source_storedClassParams S cval env phi rho in
   let member=source_storedClassMember blocks g rd in
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpPositiveIndexCoverage blocks /\
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   MEM c(source_readClasses rd) /\ source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   (!prefix. source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
     source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
     source_fittedGraphKit S cval env blocks phi rho g rd prefix) ==>
   st_mem S(source_graphRecursorValue S cval env blocks phi rho g rd c fvs major)
    (interp S cval env(source_readAt 0 ty)phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_GRAPH_RECURSOR_VALUE] THEN MATCH_MP_TAC SOURCE_READY_RECURSOR_VALUE_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`slot:num`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `values:V list` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_ACCEPTED_RECURSOR_GRAPH_INPUT) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READY_RECURSOR_PREFIX_GRADED THEN
    MAP_EVERY EXISTS_TAC[`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fittedGraphKit S cval env blocks phi rho g(source_passReading q)prefix` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `phi:kname->num`;`rho:num->V`;`g:source_class_gen`;`source_passReading q`;`prefix:V list`;
    `c_unionTagged(st_core S)(source_callRecursor(source_passReading q)c)
      (source_classPoint S(source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)
       (source_storedClassMember blocks g(source_passReading q))(source_callRecursor(source_passReading q)c)indices)v`]
    SOURCE_FITTED_GRAPH_AT_MEMBER) THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  (fun goal -> let envth=ASSUME `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` and
    valuesth=ASSUME `(values:V list)=APPEND prefix(APPEND indices[v])` in
    (RULE_ASSUM_TAC(REWRITE_RULE[envth;valuesth]) THEN ASSUME_TAC envth THEN ASSUME_TAC valuesth)goal) THEN
  ASM_SIMP_TAC[SOURCE_GRAPH_RECURSOR_LEAF;SOURCE_RECURSOR_ARGUMENT_PARTS_SPLIT;LET_DEF;LET_END_DEF;FST;SND]);;
let source_anyfuel_container_graph_value_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_RECURSOR_VALUE",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_GRAPH_RECURSOR_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_graph_value_theorems;;
