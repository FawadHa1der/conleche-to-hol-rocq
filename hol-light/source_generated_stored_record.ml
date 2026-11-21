(* Every executed generated class resolves to a concrete installed former
   and its persistent carrier record, including both own and prior classes. *)
open Con_leche;;
open Source_generated_stored_maps;;
open Source_pass_former_caps;;
open Source_pass_container_retained;;
let SOURCE_PASS_MAJOR_FORMER_PRESENT = prove
 (`!r fe p isRec q major np.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major ==>
   ?cv caps. Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_majorInd major)=SOME(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `actual:num`)) THEN
    MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
      `source_majorInd major`;`actual:num`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
    DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN
    ASM_MESON_TAC[SOURCE_PASS_CTOR_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`i:num`;`np:num`]SOURCE_PASS_OWN_MAJOR_CTOR_NAMES) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_STORED_CLASS_RECORD = prove
 (`!S cval env blocks g rd k cv caps.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   source_lfpSupportedState S env cval blocks /\ Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) ==>
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   m<source_lfpMembers D /\ source_lfpFormerRecord S D env cval /\
   source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D /\
   source_lfpConstructorDomains S D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_STORED_CLASS_DATA;SOURCE_STORED_CLASS_MEMBER] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_majorInd(source_storedClassMajor g rd k)`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_DATUM_SUPPORTED) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD]);;
let SOURCE_PASS_GENERATED_STORED_RECORD = prove
 (`!S cval env blocks r fe p isRec q tys g rd k np.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\ source_lfpSupportedState S env cval blocks ==>
   ?cv caps. Env_find env(source_majorInd major)=SOME(CIIndAll cv caps) /\
    MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    m<source_lfpMembers D /\ source_lfpFormerRecord S D env cval /\
    source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ cv_lparams cv=source_lfpLparams D /\
    source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
    (source_storedClassMajor g rd k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`]SOURCE_PASS_MAJOR_FORMER_PRESENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_CLASS_RECORD) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
let source_generated_stored_record_theorems=[
 "SOURCE_PASS_MAJOR_FORMER_PRESENT",SOURCE_PASS_MAJOR_FORMER_PRESENT;
 "SOURCE_STORED_CLASS_RECORD",SOURCE_STORED_CLASS_RECORD;
 "SOURCE_PASS_GENERATED_STORED_RECORD",SOURCE_PASS_GENERATED_STORED_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED STORED RECORD VERIFIED] %s\n%!" name)source_generated_stored_record_theorems;;
