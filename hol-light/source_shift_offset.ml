(* Exact offset and projection-head fast paths under source depth renaming. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_calls;;
open Source_shift_equality_guards;;
let SOURCE_DEPTH_BOOL_SHORTCUT = prove
 (`!env r p d a. source_callsShift env r /\ p<=d /\ source_frame d a ==>
   source_boolTrueShortcut r env(SUC d)(source_depthShift p a)=source_boolTrueShortcut r env d a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];REWRITE_TAC[SOURCE_DEPTH_IS_BOOL_TRUE]]);;
let SOURCE_DEPTH_DEFEQ_OFFSET = prove
 (`!env r p d a b. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_defeqOffset r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqOffset r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_OFFSET;SOURCE_DEPTH_IS_NAT_ZERO;SOURCE_DEPTH_IS_LITERAL;SOURCE_DEPTH_NAT_PRED] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `x:kexpr` ASSUME_TAC)(ISPEC `source_natPred a`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `y:kexpr` ASSUME_TAC)(ISPEC `source_natPred b`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_NAT_PRED_FRAME]);;
let SOURCE_DEPTH_TRY_PROJECTION = prove
 (`!env r p d e. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   source_tryUnfoldProjApp r env(SUC d)(source_depthShift p e)=
   source_depthMap(source_optionMap(source_depthShift p))(source_tryUnfoldProjApp r env d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_DEPTH_PROJECTION_HEAD] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT_INJECTIVE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP]);;
let source_shift_offset_theorems = [
 "SOURCE_DEPTH_BOOL_SHORTCUT",SOURCE_DEPTH_BOOL_SHORTCUT;
 "SOURCE_DEPTH_DEFEQ_OFFSET",SOURCE_DEPTH_DEFEQ_OFFSET;
 "SOURCE_DEPTH_TRY_PROJECTION",SOURCE_DEPTH_TRY_PROJECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT OFFSET VERIFIED] %s\n%!" name)source_shift_offset_theorems;;
