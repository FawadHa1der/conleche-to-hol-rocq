(* Checked distinct parameter names make the exact source universe
   substitution recover its supplied level vector, position for position. *)
open Con_leche;;
open Level_compare;;
open Source_declaration_checks;;
let UC_SUBST_PARAMETER_VECTOR = prove
 (`!ks us. source_nameNodup ks /\ LENGTH us=LENGTH ks ==>
   MAP(uc_subst ks us)(MAP LParam ks)=us`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL;MAP] THEN MESON_TAC[];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `us:klevel list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_NAME_NODUP;LENGTH;NOT_SUC;SUC_INJ] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;MAP;UC_SUBST;UC_SUBST_GO;UC_SUBST_HEAD] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS `MAP(\k. uc_subst_go t a1 k)t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `k:kname` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(h:kname=k)` ASSUME_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `a1:klevel list`) THEN
    ASM_REWRITE_TAC[GSYM MAP_o;o_DEF;UC_SUBST]]);;
let source_universe_parameters_theorems=["UC_SUBST_PARAMETER_VECTOR",UC_SUBST_PARAMETER_VECTOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE UNIVERSE PARAMETERS VERIFIED] %s\n%!" name)source_universe_parameters_theorems;;
