(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_callee_metadata;;
open Source_anyfuel_prefix;;
open Source_class_union;;
open Source_container_generated_record;;
open Source_container_lfp_state;;
open Source_fitted_class_union;;
open Source_generated_bound;;
open Source_generated_call_callee;;
open Source_generated_class_bounds;;
open Source_generated_stored_maps;;
open Source_generation_ready;;
open Source_hole_spines;;
open Source_positive_generated_bound;;
open Source_recursor_fitted_domain;;
open Source_stored_lfp_state;;
open Source_stored_positive_indices;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_ACCEPTED_RECURSOR_GRAPH_INPUT = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g c np phi rho slot fvs major ty values.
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
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    st_mem S(c_unionTagged(st_core S)tag(source_classPoint S data levels member tag indices)v)
      (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels(params prefix g rd)member) /\
    interp S cval env(source_recursorResult g c fvs major)phi(source_consValues values rho)=
     source_generatedBound S data member g rd prefix
      (c_unionTagged(st_core S)tag(source_classPoint S data levels member tag indices)v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`c:num`,`t:num`])
    (fst(strip_forall(concl SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA))))SOURCE_ANYFUEL_CONTAINER_SELECTED_CALLEE_METADATA) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`source_passReading q`;`c:num`]SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`g:source_class_gen`]SOURCE_PASS_GENERATED_CLASS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c<LENGTH(source_genClasses g)` ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`source_passReading q`;`source_callRecursor(source_passReading q)c`;`np:num`]
    SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_MAJOR] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv':constant_val`(X_CHOOSE_THEN `caps':ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `cv':constant_val=cv /\ caps':ind_caps=caps` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `cv':constant_val=cv`;ASSUME `caps':ind_caps=caps`]) THEN
  MP_TAC(SPECL(List.map(vsubst[
    `source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`D:source_lfp_datum`;
    `source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c)`,`m:num`])
    (fst(strip_forall(concl SOURCE_FITTING_RECURSOR_STORED_FITS))))SOURCE_FITTING_RECURSOR_STORED_FITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_storedClassLevels blocks g(source_passReading q)phi(source_callRecursor(source_passReading q)c)=
    Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
    source_storedClassParams S cval env phi rho prefix g(source_passReading q)(source_callRecursor(source_passReading q)c)=
    source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS;SOURCE_STORED_CLASS_MAJOR];ALL_TAC] THEN
  (fun goal ->
    let known tm=snd(List.find(fun(_,th)->aconv(concl th)tm)(fst goal)) in
    let th=known `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` and
      blockth=known `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]` in
    let lps=known(rand(concl(REWRITE_CONV[blockth]
      `cv_lparams cv=source_lfpLparams(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))`))) in
    (RULE_ASSUM_TAC(REWRITE_RULE[th;lps;blockth]) THEN
     ASSUME_TAC th THEN ASSUME_TAC lps THEN ASSUME_TAC blockth)goal) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FITTED_CLASS_UNION_MEMBER THEN ASM_REWRITE_TAC[SOURCE_CLASS_CARRIER;SOURCE_CLASS_POINT];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_lfpIndexLevel(source_storedClassData blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))
    (source_storedClassLevels blocks g(source_passReading q)phi(source_callRecursor(source_passReading q)c))
    (source_storedClassMember blocks g(source_passReading q)(source_callRecursor(source_passReading q)c))=0)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`] THEN
    ASM_MESON_TAC[SOURCE_LFP_POSITIVE_INDEX_COVERAGE;SOURCE_LFP_POSITIVE_INDICES];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g(source_passReading q)`;
    `source_storedClassLevels blocks g(source_passReading q)phi`;`source_storedClassMember blocks g(source_passReading q)`;
    `g:source_class_gen`;`source_passReading q`;`prefix:V list`;`source_callRecursor(source_passReading q)c`;
    `indices:V list`;`v:V`]SOURCE_GENERATED_BOUND_POSITIVE) THEN
  REWRITE_TAC[ASSUME `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]`] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_passReading q`;`source_callRecursor(source_passReading q)c`;`slot:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_GENERATED_MOTIVE_VALUE_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GENERATION_READY];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[SPINE_APPS_APPEND;spine_apps]]);;
let source_anyfuel_container_recursor_input_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_ACCEPTED_RECURSOR_GRAPH_INPUT",SOURCE_ANYFUEL_CONTAINER_ACCEPTED_RECURSOR_GRAPH_INPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_recursor_input_theorems;;
