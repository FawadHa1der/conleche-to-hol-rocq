(* The source's erased large-elimination guard leaves at most one
   constructor position. This is an operational count, not injectivity
   of the erased constructor representation. *)
open Con_leche;;
open Source_generator_erased_guards;;
open Source_pass_former_caps;;
let SOURCE_MEMBER_CTOR_COUNT_BOUND = prove
 (`!members ms. MEM ms members ==> LENGTH(source_ms_ctors ms)<=source_numCtorsOf members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_NUM_CTORS_OF] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [REWRITE_TAC[LE_ADD];ASM_MESON_TAC[LE_TRANS;LE_ADD;ADD_SYM]]);;
let SOURCE_SINGLE_CTOR_ROW_INDEX = prove
 (`!p m j cv nf. m<LENGTH(source_bs_members p) /\
   (source_numCtorsOf(source_bs_members p)=0 \/ source_numCtorsOf(source_bs_members p)=1) /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) ==> j=0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(source_ms_ctors(source_blockMemberAt p m))<=source_numCtorsOf(source_bs_members p)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_MEMBER_CTOR_COUNT_BOUND THEN ASM_SIMP_TAC[SOURCE_BLOCK_MEMBER_AT] THEN
    REWRITE_TAC[MEM_EXISTS_EL] THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(source_ms_ctors(source_blockMemberAt p m))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `j<source_numCtorsOf(source_bs_members p)` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH(source_ms_ctors(source_blockMemberAt p m))` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_numCtorsOf(source_bs_members p)=0 \/ source_numCtorsOf(source_bs_members p)=1` THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [UNDISCH_TAC `j<0` THEN REWRITE_TAC[CONJUNCT1 LT];
    UNDISCH_TAC `j<1` THEN REWRITE_TAC[ONE;LT_SUC_LE] THEN MESON_TAC[LE_ANTISYM;LE_0]]);;
let SOURCE_PASS_OWN_MAJOR_ROW = prove
 (`!r fe p isRec q major i.
   source_checkBlockPass r fe p isRec=INR q /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_majorMember major=SOME i ==>
   i<LENGTH(source_bs_members(source_passShape q)) /\
   source_majorCtors major=source_ms_ctors(source_blockMemberAt(source_passShape q)i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major` THEN
  ASM_REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_passCtors q=MAP source_ms_ctors(source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
      SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  UNDISCH_TAC `source_nthOption(source_passCtors q)i=SOME(source_majorCtors major)` THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
  ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_BLOCK_MEMBER_AT]);;
let source_erased_ctor_positions_theorems=[
 "SOURCE_MEMBER_CTOR_COUNT_BOUND",SOURCE_MEMBER_CTOR_COUNT_BOUND;
 "SOURCE_SINGLE_CTOR_ROW_INDEX",SOURCE_SINGLE_CTOR_ROW_INDEX;
 "SOURCE_PASS_OWN_MAJOR_ROW",SOURCE_PASS_OWN_MAJOR_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ERASED CTOR POSITIONS VERIFIED] %s\n%!" name)source_erased_ctor_positions_theorems;;
