(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_core_decoded_ctor_value;;
open Source_anyfuel_container_core_decoded_fields;;
open Source_anyfuel_container_core_decoded_results;;
open Source_anyfuel_prefix;;
open Source_block_telescope;;
open Source_container_lfp_state;;
open Source_decoded_result_values;;
open Source_generated_bound;;
open Source_generated_stored_maps;;
open Source_generation_ready;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_member_holes;;
open Source_ordinary_bounded_reading;;
open Source_pass_decoded_fields;;
open Source_ready_recursor_bounds;;
open Source_syntax;;
open Spine_model;;

let SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CONCLUSION = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g rd k j u xs phi rho prefix np fvs result s.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   let x=source_callCtor g rd k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_pureKnot mode anyFuel)env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorValueCoverage S cval env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])(source_callClass rd k)=SOME s /\
   ~(source_lfpIndexLevel D(source_storedClassLevels blocks g rd phi k)(source_storedClassMember blocks g rd k)=0) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (source_ordinaryConclusion g(source_callClass rd k)x fvs result))phi(source_consValues(APPEND prefix xs)rho)=
   source_generatedBound S(source_storedClassData blocks g rd)(source_storedClassMember blocks g rd)g rd prefix u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY(fun th -> MP_TAC(SPECL(fst(strip_forall(concl th)))th) THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC])
   [SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_FIELD_FIT;SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_RESULTS;SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CTOR_VALUE] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=source_ctorNumFields(source_callCtor g rd k j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`k:num`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]
    SOURCE_GENERATED_MOTIVE_VALUE_READING) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_GENERATION_READY];DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
    `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
    `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`;`g:source_class_gen`;`rd:source_class_read`;
    `prefix:V list`]SOURCE_DECODED_GENERATED_BOUND) THEN
  ASM_REWRITE_TAC[SPINE_APPS_APPEND;spine_apps] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`;`s:num`]SOURCE_READY_SELECTED_MOTVAR_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`]SOURCE_READY_MAJOR_PREFIX_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readAt(LENGTH(source_genPrefix g))
    (EConst(cv_name(source_ctorVal(source_callCtor g rd k j)))(source_majorLevels(source_storedClassMajor g rd k)))=
    EConst(cv_name(source_ctorVal(source_callCtor g rd k j)))(source_majorLevels(source_storedClassMajor g rd k))`
    ASSUME_TAC THENL [REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`;`source_callCtor g rd k j`;`LENGTH(source_genPrefix g)`;
    `fvs:kexpr list`;`result:kexpr`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues prefix rho`]SOURCE_ORDINARY_CONCLUSION_BOUNDED_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR;SOURCE_CONS_VALUES_APPEND] THEN ASM_MESON_TAC[]);;
let source_anyfuel_container_core_decoded_conclusion_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CONCLUSION",SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_CONCLUSION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_core_decoded_conclusion_theorems;;
