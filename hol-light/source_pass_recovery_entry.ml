(* Selected former metadata is read back to the actual former-only stage.
   Constructor installation preserves the exact CIIndAll entry, so this
   uses the same stored datum as the generated graph. *)
open Con_leche;;
open Source_generated_stored_record;;
let SOURCE_PASS_MAJOR_FORMER_BEFORE = prove
 (`!r fe p isRec q major.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major ==>
   ?cv caps. Env_find(source_flattenEnv(source_passEnv q))(source_majorInd major)=SOME(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `actual:num`)) THEN
    MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
      `source_majorInd major`;`actual:num`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=SOME(source_majorInd major)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`before:kenv`;
    `source_passFormers q`;`source_passShape q`;`i:num`;`source_majorInd major`]SOURCE_ACCEPTED_FORMER_NAME_CAPS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_PASS_FORMER_ENTRY_BEFORE = prove
 (`!r fe p isRec q major np D m cv caps.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_lfpFormerEntry D(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    m(source_majorInd major)cv caps ==>
   source_lfpFormerEntry D(source_flattenEnv(source_passEnv q))m(source_majorInd major)cv caps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`]SOURCE_PASS_MAJOR_FORMER_BEFORE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `cps:ind_caps` ASSUME_TAC)) THEN
  SUBGOAL_THEN `Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_majorInd major)=SOME(CIIndAll former cps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_CTOR_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpFormerEntry D(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    m(source_majorInd major)cv caps` THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(former:constant_val)=cv /\ (cps:ind_caps)=caps` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let source_pass_recovery_entry_theorems=[
 "SOURCE_PASS_MAJOR_FORMER_BEFORE",SOURCE_PASS_MAJOR_FORMER_BEFORE;
 "SOURCE_PASS_FORMER_ENTRY_BEFORE",SOURCE_PASS_FORMER_ENTRY_BEFORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS RECOVERY ENTRY VERIFIED] %s\n%!" name)source_pass_recovery_entry_theorems;;
