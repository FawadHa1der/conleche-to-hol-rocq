(* The real block context builder derives all parameter/member bindings
   from the closed declarations it actually reads. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_records;;
open Source_nest_context;;
open Source_open_bindings;;
open Source_hole_bindings;;
let SOURCE_BLOCK_NEST_CONTEXT_RUN = prove
 (`!p cvs find ctx hs. source_blockNestCtx p cvs find=INR(ctx,hs) <=>
   ?cv q. source_nthOption cvs 0=SOME cv /\ source_openPisAtFvars(source_bs_nP p)(cv_type cv)0=SOME q /\
   ctx=SourceNestCtx(source_memberNames p)(source_blockLps p)(source_bs_nP p)(source_blockNIdxs p)(FST q)(source_bs_resSort p)find /\
   source_nestHoles ctx=SOME hs`,
  REWRITE_TAC[SOURCE_BLOCK_NEST_CTX;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;
    injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_BLOCK_NEST_BINDINGS = prove
 (`!p cvs find ctx hs.
   (!cv. MEM cv cvs ==> source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0) /\
   (!n cv caps. find n=SOME(CIIndAll cv caps) ==> source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0) /\
   source_blockNestCtx p cvs find=INR(ctx,hs) ==> source_boundVariables(APPEND(source_ctxParams ctx)hs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(FST(q:kexpr list#kexpr))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_bs_nP p`;`cv_type cv`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`]
      SOURCE_CLOSED_OPEN_BINDINGS) THEN ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_HOLES_BOUND THEN ASM_REWRITE_TAC[SOURCE_CTXPARAMS;SOURCE_CTXNUMPARAMS;SOURCE_CTXFIND] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR];ASM_MESON_TAC[]]);;
let source_block_bindings_theorems = [
 "SOURCE_BLOCK_NEST_CONTEXT_RUN",SOURCE_BLOCK_NEST_CONTEXT_RUN;
 "SOURCE_BLOCK_NEST_BINDINGS",SOURCE_BLOCK_NEST_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK BINDINGS VERIFIED] %s\n%!" name)source_block_bindings_theorems;;
