(* Exact stored positions under the executed positive outside-major guard. *)
open Con_leche;;
open Source_block_telescope;;
open Source_nest_records;;
open Source_pass_former_caps;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
open Source_target_major;;
open Source_major_stored_position;;
open Source_major_stored_reverse;;
open Source_positive_major_stored_position;;
open Source_pass_positive_ctor_retained;;
let SOURCE_PASS_POSITIVE_MAJOR_STORED_COUNT = prove
 (`!S priorval blocks r fe p isRec q major np D m former caps.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\
   source_lfpFormerEntry D env m(source_majorInd major)former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorReturnGuards D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) ==>
   LENGTH(source_majorCtors major)=LENGTH(source_lfpCtorNames D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;`r:source_calls`;
      `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`major:source_target_major`;`np:num`]
      SOURCE_PASS_OUTSIDE_POSITIVE_CTORS_RETAINED) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `actual:num`) THEN
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_CTOR_COUNT THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;
      `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
      `source_majorInd major`;`former:constant_val`;`caps:ind_caps`;
      `SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))))`;
      `actual:num`] THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`i:num`;`np:num`]SOURCE_PASS_OWN_MAJOR_CTOR_NAMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `caps=source_blockCapsAt(source_passShape q)i isRec` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  MP_TAC(AP_TERM `LENGTH:kname list->num`(ASSUME
    `caps_ctors(source_blockCapsAt(source_passShape q)i isRec)=MAP(\ca:constant_val#num. cv_name(FST ca))(source_majorCtors major)`)) THEN
  REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let SOURCE_PASS_POSITIVE_MAJOR_STORED_ROW = prove
 (`!S priorval blocks r fe p isRec q major np D m former caps j cv nf.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\
   source_lfpFormerEntry D env m(source_majorInd major)former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorReturnGuards D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   source_nthOption(source_majorCtors major)j=SOME(cv,nf) ==>
   ?fs. source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_POSITIVE_MAJOR_STORED_COUNT)))SOURCE_PASS_POSITIVE_MAJOR_STORED_COUNT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(source_lfpCtorNames D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpCtorNames D m)j=SOME(EL j(source_lfpCtorNames D m))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;
    `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;
    `m:num`;`j:num`;`EL j(source_lfpCtorNames D m)`]SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `actual:constant_val`(X_CHOOSE_THEN `fields:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL(List.map(vsubst[`actual:constant_val`,`cv:constant_val`;`fields:num`,`nf:num`])
    (fst(strip_forall(concl SOURCE_PASS_POSITIVE_MAJOR_STORED_POSITION))))SOURCE_PASS_POSITIVE_MAJOR_STORED_POSITION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_MESON_TAC[]);;
let source_positive_major_stored_reverse_theorems=[
 "SOURCE_PASS_POSITIVE_MAJOR_STORED_COUNT",SOURCE_PASS_POSITIVE_MAJOR_STORED_COUNT;
 "SOURCE_PASS_POSITIVE_MAJOR_STORED_ROW",SOURCE_PASS_POSITIVE_MAJOR_STORED_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE MAJOR STORED VERIFIED] %s\n%!" name)source_positive_major_stored_reverse_theorems;;
