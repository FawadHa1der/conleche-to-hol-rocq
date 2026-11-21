(* The actual own/outside major row has the exact persistent constructor
   position. Both paths use executed lookups; no row permutation is assumed. *)
open Con_leche;;
open Source_pass_former_caps;;
open Source_pass_container_retained;;
open Source_pass_ctor_metadata;;
open Source_stored_container_positions;;
let SOURCE_CTOR_ROW_LOOKUP_POSITION = prove
 (`!css cs np env j name cv count nf.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_flat css)) /\ MEM cs css /\
   source_nthOption(MAP(\ca. cv_name(FST ca))cs)j=SOME name /\
   Env_find(source_consBlockCtors np css env)name=SOME(CICtor cv count nf) ==>
   source_nthOption cs j=SOME(cv,nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nthOption(MAP(\ca:constant_val#num. cv_name(FST ca))cs)j=SOME name` THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:constant_val#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM(ca:constant_val#num)(source_flat css)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`source_flat(css:((constant_val#num)list)list)`;`np:num`;`env:kenv`;
    `FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`]SOURCE_CTORS_LOOKUP_MEMBER) THEN
  ASM_REWRITE_TAC[PAIR;GSYM SOURCE_BLOCK_CTORS_FLAT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=cv /\ SND ca=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ASM_MESON_TAC[PAIR]]);;
let SOURCE_PASS_MAJOR_STORED_POSITION = prove
 (`!S priorval blocks r fe p isRec q major np D m former caps j cv nf.
   let env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) in
   source_lfpReadingState S(source_flattenEnv fe)priorval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_lfpFormerEntry D env m(source_majorInd major)former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\ source_lfpCtorReturnGuards D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) ==>
   source_nthOption(source_majorCtors major)j=SOME(cv,nf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_majorMember major`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;`r:source_calls`;
      `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`major:source_target_major`;`np:num`]
      SOURCE_PASS_OUTSIDE_CTORS_RETAINED) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `actual:num`) THEN
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_CTOR_POSITION THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;
      `source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))`;`m:num`;
      `source_majorInd major`;`former:constant_val`;`caps:ind_caps`;
      `SourceNestCtx [] [] 0 [] [] LZero(Env_find(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))))`;
      `actual:num`;`cv_name cv`] THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`i:num`;`np:num`]SOURCE_PASS_OWN_MAJOR_CTOR_NAMES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `caps=source_blockCapsAt(source_passShape q)i isRec` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY;injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpCtorNames D m=MAP(\ca. cv_name(FST ca))(source_majorCtors major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CTOR_ROW_LOOKUP_POSITION THEN
  MAP_EVERY EXISTS_TAC[`source_passCtors q`;`np:num`;`source_flattenEnv(source_passEnv q)`;
    `cv_name cv`;`LENGTH(source_lfpParams D)`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_PASS_CTOR_NAMES];ALL_TAC] THEN
  UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let source_major_stored_position_theorems=[
 "SOURCE_CTOR_ROW_LOOKUP_POSITION",SOURCE_CTOR_ROW_LOOKUP_POSITION;
 "SOURCE_PASS_MAJOR_STORED_POSITION",SOURCE_PASS_MAJOR_STORED_POSITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MAJOR STORED POSITION VERIFIED] %s\n%!" name)source_major_stored_position_theorems;;
