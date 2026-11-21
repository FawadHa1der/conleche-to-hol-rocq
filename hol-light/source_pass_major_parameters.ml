(* The actual class parameter count agrees with the selected installed
   record. Prior containers retain the entire count/list query, while
   own members use the caps written by the executed former installation. *)
open Con_leche;;
open Source_major_arity_run;;
open Source_pass_former_caps;;
open Source_pass_container_retained;;
let SOURCE_PASS_OUTSIDE_CONTAINER_EQUAL = prove
 (`!S priorval blocks r fe p isRec q major np.
   source_lfpReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorMember major=NONE ==>
   source_targetCtorsOf(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))(source_majorInd major)=
    source_targetCtorsOf(source_flattenEnv(source_passEnv q))(source_majorInd major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `actual:num`)) THEN
  MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_flattenEnv(source_passEnv q)))`;
    `source_majorInd major`;`actual:num`;`source_majorCtors major`]SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN
  ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  SUBGOAL_THEN `Env_find(source_flattenEnv fe)(source_majorInd major)=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PASS_OUTSIDE_FORMER_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth(source_flattenEnv fe)(source_flattenEnv(source_passEnv q)) /\
    source_lookupGrowth(source_flattenEnv fe)(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN EXISTS_TAC `source_flattenEnv(source_passEnv q)` THEN
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_LOOKUP_GROWTH;SOURCE_PASS_CTOR_LOOKUP_GROWTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_flattenEnv(source_passEnv q)`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_STORED_CONTAINER_PRESENT_GROWTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `source_majorInd major`;`cv:constant_val`;`caps:ind_caps`]SOURCE_STORED_CONTAINER_PRESENT_GROWTH) THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_PASS_MAJOR_PARAMETER_COUNT = prove
 (`!S priorval priorBlocks r fe p isRec q major np D m cv caps.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major /\
   source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D ==>
   source_majorNumParams major=LENGTH(source_lfpParams D) /\ LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_majorArgs major)=source_majorNumParams major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MAJOR_ARITY_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
      `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `major:source_target_major`;`np:num`]SOURCE_PASS_OUTSIDE_CONTAINER_EQUAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
      `SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))))`;
      `source_majorInd major`;`cv:constant_val`;`caps:ind_caps`;`m:num`;`source_majorCtors major`] THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
    UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`i:num`;`np:num`]SOURCE_PASS_OWN_MAJOR_CTOR_NAMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `caps=source_blockCapsAt(source_passShape q)i isRec` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_BLOCK_CAPS_COMMON]);;
let source_pass_major_parameters_theorems=[
 "SOURCE_PASS_OUTSIDE_CONTAINER_EQUAL",SOURCE_PASS_OUTSIDE_CONTAINER_EQUAL;
 "SOURCE_PASS_MAJOR_PARAMETER_COUNT",SOURCE_PASS_MAJOR_PARAMETER_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS MAJOR PARAMETERS VERIFIED] %s\n%!" name)source_pass_major_parameters_theorems;;
