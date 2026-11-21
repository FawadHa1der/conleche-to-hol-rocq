(* Match the accepted own former by its real lookup, then compare the raw
   telescope retained by any selected datum. No datum identity is needed. *)
open Con_leche;;
open Source_major_index_run;;
open Source_pass_major_parameters;;
open Source_ctor_inductive_reflect;;
open Source_former_items;;
let SOURCE_PASS_OWN_FORMER_INDEX = prove
 (`!r fe p isRec q major np i cv caps.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorMember major=SOME i /\
   Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_majorInd major)=SOME(CIIndAll cv caps) ==>
   source_nthOption(source_passFormers q)i=SOME cv /\
   caps=source_blockCapsAt(source_passShape q)i isRec /\
   LENGTH(source_formerIndices(source_bs_nP(source_passShape q))cv)=
     source_ms_nIdx(source_blockMemberAt(source_passShape q)i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `out:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Env_find out(source_majorInd major)=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_memberNames(source_passShape q))i=SOME(source_majorInd major)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `source_passFormers q`;`source_passShape q`;`i:num`;`source_majorInd major`]SOURCE_ACCEPTED_FORMER_NAME_CAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `former:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(former:constant_val)=cv /\ caps=source_blockCapsAt(source_passShape q)i isRec` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BLOCK_INDS_INDEX_LENGTH THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `source_passFormers q`] THEN ASM_MESON_TAC[]);;
let SOURCE_PASS_OWN_STORED_INDEX_COUNT = prove
 (`!r fe p isRec q major np D m cv caps i.
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorIndexRun(source_passShape q)major /\ source_majorMember major=SOME i /\
   source_lfpFormerEntry D(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    m(source_majorInd major)cv caps ==>
   source_majorNumIndices major=LENGTH(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`np:num`;`i:num`;`cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_OWN_FORMER_INDEX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams D)=source_bs_nP(source_passShape q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;SOURCE_BLOCK_CAPS_COMMON];ALL_TAC] THEN
  UNDISCH_TAC `source_majorIndexRun(source_passShape q)major` THEN
  REWRITE_TAC[SOURCE_MAJOR_INDEX_RUN] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let SOURCE_PASS_MAJOR_INDEX_COUNT = prove
 (`!S priorval priorBlocks r fe p isRec q major np D m cv caps.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major /\
   source_majorIndexRun(source_passShape q)major /\
   source_lfpFormerEntry D env m(source_majorInd major)cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D ==>
   source_majorNumIndices major=LENGTH(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [ALL_TAC;
    MATCH_MP_TAC SOURCE_PASS_OWN_STORED_INDEX_COUNT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `np:num`;`cv:constant_val`;`caps:ind_caps`;`i:num`] THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`np:num`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_PASS_MAJOR_PARAMETER_COUNT) THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerEntry D(source_flattenEnv(source_passEnv q))m(source_majorInd major)cv caps` ASSUME_TAC THENL
   [UNDISCH_TAC `source_lfpFormerEntry D(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
      m(source_majorInd major)cv caps` THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN
    MESON_TAC[SOURCE_BLOCK_CTORS_INDUCTIVE_REFLECT];ALL_TAC] THEN
  UNDISCH_TAC `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_STORED_OUTSIDE_INDEX_ARITY THEN
  MAP_EVERY EXISTS_TAC[`source_flattenEnv(source_passEnv q)`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`;
    `source_majorLevels major`;`source_majorArgs major`;`s:klevel`] THEN ASM_REWRITE_TAC[]);;
let source_pass_major_indices_theorems=[
 "SOURCE_PASS_OWN_FORMER_INDEX",SOURCE_PASS_OWN_FORMER_INDEX;
 "SOURCE_PASS_OWN_STORED_INDEX_COUNT",SOURCE_PASS_OWN_STORED_INDEX_COUNT;
 "SOURCE_PASS_MAJOR_INDEX_COUNT",SOURCE_PASS_MAJOR_INDEX_COUNT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS MAJOR INDICES VERIFIED] %s\n%!" name)source_pass_major_indices_theorems;;
