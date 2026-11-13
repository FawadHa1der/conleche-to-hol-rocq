(* The source substitution preserves unlisted parameters, so substituting
   each declared universe by itself is the identity even with duplicates. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
let UC_SUBST_GO_SELF = prove
 (`!ks n. uc_subst_go ks(MAP LParam ks)n=LParam n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;UC_SUBST_GO;UC_SUBST_HEAD] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let UC_SUBST_SELF = prove
 (`!u ks. uc_subst ks(MAP LParam ks)u=u`,
  MATCH_MP_TAC level_INDUCT THEN ASM_REWRITE_TAC[UC_SUBST;UC_SUBST_GO_SELF] THEN MESON_TAC[]);;
let SOURCE_INSTANTIATE_SELF = prove
 (`!e ks. source_instantiateLevels ks(MAP LParam ks)e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_INSTANTIATELEVELS;UC_SUBST_SELF] THEN
  REPEAT CONJ_TAC THEN REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(uc_subst ks(MAP LParam ks))=(\u:klevel. u)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;UC_SUBST_SELF];REWRITE_TAC[MAP_ID]]);;
let source_self_levels_theorems=[
 "UC_SUBST_GO_SELF",UC_SUBST_GO_SELF;
 "UC_SUBST_SELF",UC_SUBST_SELF;
 "SOURCE_INSTANTIATE_SELF",SOURCE_INSTANTIATE_SELF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SELF LEVELS VERIFIED] %s\n%!" name)source_self_levels_theorems;;
