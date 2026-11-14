(* Source opening and constructor-result application preserve the exact
   free-variable bounds needed by the generated ordinary minor. *)
open Con_leche;;
open Source_opened_rule_bounds;;
open Source_generated_type_closure;;
let SOURCE_OPEN_PIS_RESULT_RANGE = prove
 (`!n e d fvs body. source_fvarRange e<=d /\
   source_openPisAtFvars n e d=SOME(fvs,body) ==> source_fvarRange body<=d+n`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange B<=d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FVARRANGE;UC_MAX_LE];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1(EFVar d A)0 B)<=SUC d` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_REFL] THEN ASM_REWRITE_TAC[LE];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_APP_ARGS_RANGE = prove
 (`!e d. source_fvarRange e<=d ==> ALL(\a. source_fvarRange a<=d)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_FVARRANGE;getAppArgs;ALL;ALL_APPEND;UC_MAX_LE] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_ORDINARY_CONCLUSION_RANGE = prove
 (`!g c x fvs res d. source_fvarRange(source_motVar g c)<=d /\ source_fvarRange res<=d /\
   ALL(\a. source_fvarRange a<=d)fvs /\
   ALL(\a. source_fvarRange a<=d)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_CONCLUSION] THEN
  MATCH_MP_TAC SOURCE_APPS_RANGE THEN ASM_REWRITE_TAC[ALL_APPEND;ALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_DROP] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_APP_ARGS_RANGE];
    MATCH_MP_TAC SOURCE_APPS_RANGE THEN ASM_REWRITE_TAC[SOURCE_FVARRANGE;LE_0;ALL_APPEND]]);;
let source_ordinary_result_bounds_theorems=[
 "SOURCE_OPEN_PIS_RESULT_RANGE",SOURCE_OPEN_PIS_RESULT_RANGE;
 "SOURCE_APP_ARGS_RANGE",SOURCE_APP_ARGS_RANGE;
 "SOURCE_ORDINARY_CONCLUSION_RANGE",SOURCE_ORDINARY_CONCLUSION_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE ORDINARY RESULT BOUNDS VERIFIED] %s\n%!" name)source_ordinary_result_bounds_theorems;;
