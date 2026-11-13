(* Exact list positions connect the mutual positivity outputs to the raw
   constructor metadata used by the installed former capabilities. *)
open Con_leche;;
open Source_nonrecursive_root;;
let SOURCE_ALL2_AT = prove
 (`!xs:A list. !ys:B list. !P:A->B->bool. !i.
   ALL2 P xs ys /\ i<LENGTH xs ==> i<LENGTH ys /\ P(EL i xs)(EL i ys)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[ALL2;LENGTH] THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[EL;HD;TL;LT_0;LT_SUC] THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_CTORS_ROWS = prove
 (`!members r env0 env p q. source_checkBlockCtors r env0 env p members=INR q ==>
   FST q=MAP(\m. source_ms_ctors(FST m))members`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_CTORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THENL
   [MESON_TAC[FST;MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `res:(constant_val#num)list#(klevel list)list`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `rest:((constant_val#num)list)list#((klevel list)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FST(res:(constant_val#num)list#(klevel list)list)=source_ms_ctors(FST(h:source_member_shape#constant_val))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL[`source_ms_ctors(FST(h:source_member_shape#constant_val))`;`r:source_calls`;`env0:kenv`;`env:kenv`;
       `cv_name(source_ms_cvT(FST(h:source_member_shape#constant_val)))`;`source_blockLps p`;`source_bs_nP p`;
       `source_ms_nIdx(FST(h:source_member_shape#constant_val))`;`source_bs_resSort p`;`source_bs_isProp p`;`source_bs_large p`;
       `SND(h:source_member_shape#constant_val)`;`res:(constant_val#num)list#(klevel list)list`]SOURCE_SUM_CTORS_PRESERVES) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `FST(rest:((constant_val#num)list)list#((klevel list)list)list)=MAP(\m. source_ms_ctors(FST m))(t:(source_member_shape#constant_val)list)`
    ASSUME_TAC THENL [FIRST_X_ASSUM(MP_TAC o SPECL[`r:source_calls`;`env0:kenv`;`env:kenv`;`p:source_block_shape`;`rest:((constant_val#num)list)list#((klevel list)list)list`]) THEN ASM_REWRITE_TAC[];UNDISCH_TAC `(CONS(FST(res:(constant_val#num)list#(klevel list)list))(FST(rest:((constant_val#num)list)list#((klevel list)list)list)),
      CONS(SND res)(SND rest))=q` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[FST;MAP]]);;
let SOURCE_ZIP_LEFT = prove
 (`!xs:A list. !ys:B list. LENGTH xs=LENGTH ys ==> MAP FST(source_zip xs ys)=xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ZIP;LENGTH;NOT_SUC;SUC_INJ;MAP;FST] THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_CTOR_ROWS = prove
 (`!r env0 env p cvs q. LENGTH(source_bs_members p)=LENGTH cvs /\
   source_checkBlockCtors r env0 env p(source_zip(source_bs_members p)cvs)=INR q ==>
   FST q=MAP source_ms_ctors(source_bs_members p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FST(q:((constant_val#num)list)list#((klevel list)list)list)=
   MAP(\m. source_ms_ctors(FST m))(source_zip(source_bs_members p)(cvs:constant_val list))` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CTORS_ROWS];ALL_TAC] THEN
  REWRITE_TAC[GSYM o_DEF;MAP_o] THEN
  ASM_SIMP_TAC[SOURCE_ZIP_LEFT]);;
let SOURCE_CTOR_RECORDS_AT = prove
 (`!p outs d lo hi m. ALL2(ALL2(source_ctorRecordClosed d lo hi))(MAP source_ms_ctors(source_bs_members p))outs /\
   m<LENGTH(source_memberNames p) ==>
   ALL2(source_ctorRecordClosed d lo hi)(source_ms_ctors(source_blockMemberAt p m))(source_getDefault outs m[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP source_ms_ctors(source_bs_members p)`;`outs:((source_nest_kind list#kexpr)list)list`;
    `ALL2(source_ctorRecordClosed d lo hi)`;`m:num`]SOURCE_ALL2_AT) THEN
  ASM_SIMP_TAC[LENGTH_MAP;EL_MAP;SOURCE_BLOCK_MEMBER_AT;SOURCE_GET_DEFAULT] THEN MESON_TAC[]);;
let source_constructor_indices_theorems=[
 "SOURCE_ALL2_AT",SOURCE_ALL2_AT;
 "SOURCE_BLOCK_CTORS_ROWS",SOURCE_BLOCK_CTORS_ROWS;
 "SOURCE_ZIP_LEFT",SOURCE_ZIP_LEFT;
 "SOURCE_CHECKED_CTOR_ROWS",SOURCE_CHECKED_CTOR_ROWS;
 "SOURCE_CTOR_RECORDS_AT",SOURCE_CTOR_RECORDS_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR INDICES VERIFIED] %s\n%!" name)source_constructor_indices_theorems;;
