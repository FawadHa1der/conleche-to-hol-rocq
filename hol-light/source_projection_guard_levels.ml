(* Source universe substitution preserves unlisted parameters, whereas the
   installed reading defaults them to zero. The source guard's zero result
   therefore remains zero in the installed reading without an extra scope
   assumption on the inferred field sorts. *)
open Con_leche;;
open Level_compare;;
open Source_projection_guard_semantics;;
let SOURCE_PROJECTION_LEVEL_ZERO_RESTRICT = prove
 (`!u alpha beta. (!n:kname. beta n=0 ==> alpha n=0) /\ Level_eval beta u=0 ==>
   Level_eval alpha u=0`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LEVEL_EVAL;NOT_SUC;LEVEL_MAX_ZERO;LEVEL_IMAX_ZERO] THEN MESON_TAC[]);;
let SOURCE_PROJECTION_SUBST_ZERO = prove
 (`!ks us phi n. Level_eval phi(uc_subst_go ks us n)=0 ==> Level_substFn phi ks us n=0`,
  REWRITE_TAC[LEVEL_SUBSTFN] THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LEVEL_SUBST_GO;LEVEL_EVAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list` list_CASES) THEN
  REWRITE_TAC[LEVEL_SUBST_GO;LEVEL_SUBST_HEAD;UC_SUBST_GO;UC_SUBST_HEAD;LEVEL_EVAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROP_PROJECTION_GUARD_INST_ZERO = prove
 (`!entry cty np nf sorts i us phi.
   i<nf /\ source_pe_fieldsort entry=source_getDefault(source_structProjGuards cty np nf sorts)i LZero /\
   uc_equiv(source_pe_structsort entry)LZero=SOME T /\ source_entryFireOk entry us ==>
   Level_eval(Level_substFn phi(source_pe_levelparams entry)us)(source_getDefault sorts i LZero)=0 /\
   (!j. j<i /\ source_structUsedLater cty np j ==>
    Level_eval(Level_substFn phi(source_pe_levelparams entry)us)(source_getDefault sorts j LZero)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_PROP_PROJECTION_GUARD_ZERO) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `!u. Level_eval(\n. Level_eval phi(uc_subst_go(source_pe_levelparams entry)us n))u=0 ==>
    Level_eval(Level_substFn phi(source_pe_levelparams entry)us)u=0` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_PROJECTION_LEVEL_ZERO_RESTRICT THEN
    EXISTS_TAC `\n:kname. Level_eval phi(uc_subst_go(source_pe_levelparams entry)us n)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_PROJECTION_SUBST_ZERO];ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;
let source_projection_guard_levels_theorems=[
 "SOURCE_PROJECTION_LEVEL_ZERO_RESTRICT",SOURCE_PROJECTION_LEVEL_ZERO_RESTRICT;
 "SOURCE_PROJECTION_SUBST_ZERO",SOURCE_PROJECTION_SUBST_ZERO;
 "SOURCE_PROP_PROJECTION_GUARD_INST_ZERO",SOURCE_PROP_PROJECTION_GUARD_INST_ZERO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION GUARD LEVELS VERIFIED] %s\n%!" name)source_projection_guard_levels_theorems;;
