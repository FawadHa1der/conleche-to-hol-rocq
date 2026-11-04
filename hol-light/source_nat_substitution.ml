(* Source shallow self-substitution preserves annotated frames and reads a
   closed monomorphic replacement at the original universe valuation. *)
open Con_leche;;
open Source_parameters;;
open Source_syntax;;
open Source_constants;;
open Source_io;;
open Source_value_install;;
open Source_nat_equations;;
let SOURCE_LEVEL_NO_PARAMS_ID = prove
 (`!u. source_levelParams [] u ==> Level_subst [] [] u=u`,
  MATCH_MP_TAC level_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LEVEL_PARAMS; LEVEL_SUBST; MEM] THEN MESON_TAC[]);;
let SOURCE_LEVEL_LIST_NO_PARAMS_ID = prove
 (`!us. ALL(source_levelParams [])us ==> MAP(Level_subst [] [])us=us`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; MAP; SOURCE_LEVEL_NO_PARAMS_ID]);;
let SOURCE_EXPR_NO_PARAMS_ID = prove
 (`!e. source_exprParams [] e ==> instL [] [] e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXPR_PARAMS; instL] THEN MESON_TAC[SOURCE_LEVEL_NO_PARAMS_ID; SOURCE_LEVEL_LIST_NO_PARAMS_ID]);;
let SOURCE_NAT_MONO_VALUE_READING = prove
 (`!S cval env value phi rho. source_closedWithParams [] value ==>
   source_valueReading S cval env value (Level_substFn phi [] [])=interp S cval env value phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_VALUE_READING; GSYM INTERP_INSTL] THEN
  SUBGOAL_THEN `instL [] [] value=value` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_EXPR_NO_PARAMS_ID; SOURCE_CLOSED_WITH_PARAMS];
    MATCH_MP_TAC SOURCE_CLOSED_READING THEN EXISTS_TAC `[]:kname list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_SUBST_CONST0_LEAVES = prove
 (`!e n value. source_fvarRange value=0 ==> source_fvarLeaves(source_substConst0 n value e)=source_fvarLeaves e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SUBST_CONST0; SOURCE_FVARLEAVES] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARLEAVES]) THEN ASM_MESON_TAC[SOURCE_ZERO_RANGE_LEAVES]);;
let SOURCE_SUBST_CONST0_FRAME = prove
 (`!e d n value. source_frame d value /\ source_frame d e ==> source_frame d (source_substConst0 n value e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SUBST_CONST0] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_FRAME_APP]);;
let source_nat_substitution_theorems = [
 "SOURCE_LEVEL_NO_PARAMS_ID",SOURCE_LEVEL_NO_PARAMS_ID;
 "SOURCE_LEVEL_LIST_NO_PARAMS_ID",SOURCE_LEVEL_LIST_NO_PARAMS_ID;
 "SOURCE_EXPR_NO_PARAMS_ID",SOURCE_EXPR_NO_PARAMS_ID;
 "SOURCE_NAT_MONO_VALUE_READING",SOURCE_NAT_MONO_VALUE_READING;
 "SOURCE_SUBST_CONST0_LEAVES",SOURCE_SUBST_CONST0_LEAVES;
 "SOURCE_SUBST_CONST0_FRAME",SOURCE_SUBST_CONST0_FRAME];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT SUBSTITUTION VERIFIED] %s\n%!" name) source_nat_substitution_theorems;;
