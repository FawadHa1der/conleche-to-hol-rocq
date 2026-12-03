(* Executed classes select an actual prior record or the appended current
   datum. Native names not selected as containers require no datum. *)
open Con_leche;;
open Source_major_ctor_source;;
open Source_nest_context;;
open Source_generated_stored_maps;;
open Source_pass_former_caps;;
open Source_pass_container_retained;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_generated_stored_record;;
open Source_stored_named_record;;
open Source_generated_positive_classes;;
open Source_pass_positive_container;;
open Source_container_lfp_state;;
open Source_stored_prior_records;;
let SOURCE_PASS_CONTAINER_MAJOR_MEMBER = prove
 (`!priorBlocks blocks current r fe p isRec q major.
   source_lfpContainerCover(source_flattenEnv fe)priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`priorBlocks:source_lfp_datum list`;`r:source_calls`;`fe:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`major:source_target_major`]
      SOURCE_PASS_OUTSIDE_POSITIVE_PRIOR_MEMBER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN ASM_REWRITE_TAC[MEM_APPEND];
    MAP_EVERY EXISTS_TAC[`current:source_lfp_datum`;`i:num`] THEN ASM_REWRITE_TAC[MEM_APPEND;MEM] THEN
    UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[]]);;
let SOURCE_STORED_NAMED_CLASS_RECORD = prove
 (`!S cval env blocks g rd k cv caps.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   source_lfpStoredRecords S env cval blocks /\ Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
   (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major)) ==>
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   m<source_lfpMembers D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D /\
   source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MEMBER] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_majorInd(source_storedClassMajor g rd k)`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_NAMED_DATUM_SUPPORTED) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k np.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\ source_lfpContainerSupportedState S env cval blocks ==>
   ?cv caps. Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
    source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\
    MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    m<source_lfpMembers D /\ source_lfpFormerRecord S D env cval /\
    source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D /\
    source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_GENERATED_POSITIVE_CONTAINERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
    (source_storedClassMajor g rd k) /\
    source_classPositiveContainer(source_flattenEnv(source_passEnv q))(source_storedClassMajor g rd k)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpContainerCover(source_flattenEnv fe)priorBlocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SCOPE_CONTAINER_COVER THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];ALL_TAC] THEN
  SUBGOAL_THEN `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=
    SOME(source_majorInd(source_storedClassMajor g rd k))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_CONTAINER_MAJOR_MEMBER THEN
    MAP_EVERY EXISTS_TAC[`priorBlocks:source_lfp_datum list`;`current:source_lfp_datum`;`r:source_calls`;
      `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`]SOURCE_PASS_MAJOR_FORMER_PRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_NAMED_CLASS_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LFP_STORED_RECORDS] THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];
    ASM_REWRITE_TAC[]]);;
let source_container_generated_record_theorems=[
 "SOURCE_PASS_CONTAINER_MAJOR_MEMBER",SOURCE_PASS_CONTAINER_MAJOR_MEMBER;
 "SOURCE_STORED_NAMED_CLASS_RECORD",SOURCE_STORED_NAMED_CLASS_RECORD;
 "SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD",SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER GENERATED RECORD VERIFIED] %s\n%!" name)source_container_generated_record_theorems;;
