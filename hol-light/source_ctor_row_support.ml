(* Exact paired positions retain any property established by the real
   constructor-row traversal, including prior normalized-field support. *)
open Con_leche;;
open Source_recorded_row_exact;;
let SOURCE_ALL2_NTH = prove
 (`!xs:A list. !ys:B list. !P j x y.
   ALL2 P xs ys /\ source_nthOption xs j=SOME x /\ source_nthOption ys j=SOME y ==> P x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`xs:A list`;`ys:B list`;`P:A->B->bool`;`j:num`]SOURCE_ALL2_AT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECORDED_PAIR_PROPERTY = prove
 (`!ctx p. !outs:((source_nest_kind list#kexpr)list)list. !P m j cv nf ks closed.
   source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2 P)(MAP source_ms_ctors(source_bs_members p))outs /\
   source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) ==>
   P(cv,nf)(ks,closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_NTH THEN
  MAP_EVERY EXISTS_TAC[`source_ms_ctors(source_blockMemberAt p m)`;
    `source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;`j:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_ctor_row_support_theorems=[
 "SOURCE_ALL2_NTH",SOURCE_ALL2_NTH;
 "SOURCE_RECORDED_PAIR_PROPERTY",SOURCE_RECORDED_PAIR_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ROW SUPPORT VERIFIED] %s\n%!" name)source_ctor_row_support_theorems;;
