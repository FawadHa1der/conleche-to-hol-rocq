(* Name restoration removes the temporary former interval while preserving
   the original parameter indices of the retained normalized type. *)
open Con_leche;;
open Source_nested_image_closure;;
open Source_telescope_read;;
let SOURCE_RESTORE_RANGE = new_definition
 `source_restoreRange src dst f <=> !i. i<src ==> (match f i with NONE -> SUC i<=dst | SOME e -> source_fvarRange e<=dst)`;;
let SOURCE_REPLACE_RESTORE_RANGE = prove
 (`!e src dst f. source_fvarRange e<=src /\ source_restoreRange src dst f ==>
   source_fvarRange(source_replaceFVars f e)<=dst`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_REPLACE_FVARS;UC_MAX_LE;LE_0;LE_SUC_LT] THEN
  REPEAT STRIP_TAC THEN
  TRY(UNDISCH_TAC `a0<src` THEN DISCH_TAC THEN UNDISCH_TAC `source_restoreRange src dst f` THEN REWRITE_TAC[SOURCE_RESTORE_RANGE] THEN
    DISCH_THEN(MP_TAC o SPEC `a0:num`) THEN ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(ISPEC `(f:num->kexpr option)a0`(cases "option")) THEN REWRITE_TAC[SOURCE_FVARRANGE]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_APPS_RANGE = prove
 (`!args f d. source_fvarRange f<=d /\ ALL(\a. source_fvarRange a<=d)args ==>
   source_fvarRange(mkAppN f args)<=d`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[mkAppN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;mkAppN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE]);;
let SOURCE_ROOT_HOLE_RESTORE_RANGE = prove
 (`!ctx. ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) ==>
   source_restoreRange(source_hiAt ctx 0)(source_ctxNumParams ctx)(source_nestHoleImg ctx [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RESTORE_RANGE] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN ASM_REWRITE_TAC[SOURCE_FVARRANGE;LE_0];ASM_MESON_TAC[NOT_LE;LE_SUC_LT]]);;
let SOURCE_NEST_STACK_RANGE = new_recursive_definition list_RECURSION
 `(!ctx. source_nestStackRange ctx [] <=> T) /\
  (!ctx h prog. source_nestStackRange ctx(CONS h prog) <=> source_nestStackRange ctx prog /\
    ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))(source_keyArgs(source_holeKey h)))`;;
let SOURCE_NEST_HOLE_RESTORE_RANGE = prove
 (`!prog ctx. source_nestStackRange ctx prog /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) ==>
   source_restoreRange(source_hiAt ctx(LENGTH prog))(source_ctxNumParams ctx)(source_nestHoleImg ctx prog)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_STACK_RANGE;LENGTH] THEN MESON_TAC[SOURCE_ROOT_HOLE_RESTORE_RANGE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_STACK_RANGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_restoreRange(source_hiAt ctx(LENGTH(t:source_nest_hole list)))(source_ctxNumParams ctx)(source_nestHoleImg ctx t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RESTORE_RANGE;LENGTH] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_0;ALL_MAP;o_DEF] THEN
    UNDISCH_TAC `ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH(t:source_nest_hole list)))(source_keyArgs(source_holeKey h))` THEN
    MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN BETA_TAC THEN
    MATCH_MP_TAC SOURCE_REPLACE_RESTORE_RANGE THEN EXISTS_TAC `source_hiAt ctx(LENGTH(t:source_nest_hole list))` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `source_restoreRange(source_hiAt ctx(LENGTH(t:source_nest_hole list)))(source_ctxNumParams ctx)(source_nestHoleImg ctx t)` THEN
    REWRITE_TAC[SOURCE_RESTORE_RANGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `i<source_hiAt ctx(SUC(LENGTH(t:source_nest_hole list)))` THEN
    UNDISCH_TAC `~(i=source_hiAt ctx(LENGTH(t:source_nest_hole list)))` THEN REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LT_SUC_LE;LT_LE]]);;
let source_restored_range_theorems=[
 "SOURCE_REPLACE_RESTORE_RANGE",SOURCE_REPLACE_RESTORE_RANGE;
 "SOURCE_APPS_RANGE",SOURCE_APPS_RANGE;
 "SOURCE_ROOT_HOLE_RESTORE_RANGE",SOURCE_ROOT_HOLE_RESTORE_RANGE;
 "SOURCE_NEST_HOLE_RESTORE_RANGE",SOURCE_NEST_HOLE_RESTORE_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESTORED RANGE VERIFIED] %s\n%!" name)source_restored_range_theorems;;
