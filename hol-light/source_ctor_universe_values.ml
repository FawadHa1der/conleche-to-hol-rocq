(* Constructor and former heads share one declared semantic valuation.
   This is an equality of the exact assignments, without a global support
   premise on arbitrary constant values or index-universe choices. *)
open Con_leche;;
open Source_projected_values;;
open Level_compare;;
let SOURCE_SUBST_GO_UNDECLARED = prove
 (`!ks us n. ~MEM n ks ==> Level_subst_go ks us n=LZero`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LEVEL_SUBST_GO];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list`(cases "list")) THEN
  REWRITE_TAC[MEM;DE_MORGAN_THM;LEVEL_SUBST_GO;LEVEL_SUBST_HEAD] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_DECLARED_SUBST_RESTRICT = prove
 (`!ks phi us. Level_substFn(Level_substFn phi ks us)ks(MAP LParam ks)=Level_substFn phi ks us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:kname` THEN
  ASM_CASES_TAC `MEM(n:kname)ks` THENL
   [ASM_SIMP_TAC[SOURCE_RESTRICT_MEMBER];
    ASM_SIMP_TAC[LEVEL_SUBSTFN;SOURCE_SUBST_ID_GO;SOURCE_SUBST_GO_UNDECLARED;LEVEL_EVAL]]);;
let SOURCE_EQUIV_SUBST_FUNCTION = prove
 (`!phi ks us vs. uc_equivList us vs=SOME T ==> Level_substFn phi ks us=Level_substFn phi ks vs`,
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[UC_EQUIVLIST_SUBSTFN]);;
let SOURCE_INSTANTIATED_NAMED_CTOR = prove
 (`!S cval env next out ctx iws p outs cv nf j closed phi us.
   source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed(Level_substFn phi(cv_lparams cv)us)=
   source_holeFamily S next out(Level_substFn phi(cv_lparams cv)us)(\i. st_empty S)
    (source_formerParameters(source_ctxNumParams ctx)cv)
    (\values. source_recordedCtorAt S cval env(Level_substFn phi(cv_lparams cv)us)ctx(\i. st_empty S)values iws p outs j nf closed)`,
  REWRITE_TAC[SOURCE_NAMED_RECORDED_CTOR;LET_DEF;LET_END_DEF;SOURCE_DECLARED_SUBST_RESTRICT]);;
let source_ctor_universe_values_theorems=[
 "SOURCE_SUBST_GO_UNDECLARED",SOURCE_SUBST_GO_UNDECLARED;
 "SOURCE_DECLARED_SUBST_RESTRICT",SOURCE_DECLARED_SUBST_RESTRICT;
 "SOURCE_EQUIV_SUBST_FUNCTION",SOURCE_EQUIV_SUBST_FUNCTION;
 "SOURCE_INSTANTIATED_NAMED_CTOR",SOURCE_INSTANTIATED_NAMED_CTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR UNIVERSE VALUES VERIFIED] %s\n%!" name)source_ctor_universe_values_theorems;;
