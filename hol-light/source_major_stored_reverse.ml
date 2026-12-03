(* The executed major constructor list has exactly the stored row count.
   Its selected position therefore recovers a stored row before decoding. *)
open Con_leche;;
open Source_major_stored_position;;
let SOURCE_LFP_CONTAINER_CTOR_COUNT = prove
 (`!S D env m ind former caps ctx actual cs.
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorReturnGuards D env /\ m<source_lfpMembers D /\
   source_nthOption(source_lfpNames D)m=SOME ind /\ source_lfpFormerEntry D env m ind former caps /\
   source_ctxFind ctx=Env_find env /\ source_nestContainer ctx ind=SOME(actual,cs) ==>
   LENGTH(cs:(constant_val#num)list)=LENGTH(source_lfpCtorNames D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env ind=SOME(CIIndAll former caps) /\ caps_ctors caps=source_lfpCtorNames D m`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`ind:kname`;`former:constant_val`;`caps:ind_caps`;`actual:num`;`cs:(constant_val#num)list`]
    SOURCE_NEST_CONTAINER_CTOR_LIST) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_MAP] THEN MATCH_MP_TAC SOURCE_FILTER_MAP_TOTAL_LENGTH THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`ind:kname`;`former:constant_val`;`caps:ind_caps`]
    SOURCE_LFP_CONTAINER_FILTER_TOTAL) THEN ASM_REWRITE_TAC[]);;
let SOURCE_PASS_MAJOR_STORED_COUNT = prove
 (`!S priorval blocks r fe p isRec q major np D m former caps.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_lfpFormerEntry D env m(source_majorInd major)former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorReturnGuards D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) ==>
   LENGTH(source_majorCtors major)=LENGTH(source_lfpCtorNames D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;`r:source_calls`;
      `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`major:source_target_major`;`np:num`]
      SOURCE_PASS_OUTSIDE_CTORS_RETAINED) THEN ASM_REWRITE_TAC[] THEN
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
let SOURCE_PASS_MAJOR_STORED_ROW = prove
 (`!S priorval blocks r fe p isRec q major np D m former caps j cv nf.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_lfpFormerEntry D env m(source_majorInd major)former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorReturnGuards D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   source_nthOption(source_majorCtors major)j=SOME(cv,nf) ==>
   ?fs. source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_MAJOR_STORED_COUNT)))SOURCE_PASS_MAJOR_STORED_COUNT) THEN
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
    (fst(strip_forall(concl SOURCE_PASS_MAJOR_STORED_POSITION))))SOURCE_PASS_MAJOR_STORED_POSITION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ (fields:num)=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_MESON_TAC[]);;
let source_major_stored_reverse_theorems=[
 "SOURCE_LFP_CONTAINER_CTOR_COUNT",SOURCE_LFP_CONTAINER_CTOR_COUNT;
 "SOURCE_PASS_MAJOR_STORED_COUNT",SOURCE_PASS_MAJOR_STORED_COUNT;
 "SOURCE_PASS_MAJOR_STORED_ROW",SOURCE_PASS_MAJOR_STORED_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR STORED REVERSE VERIFIED] %s\n%!" name)source_major_stored_reverse_theorems;;
