(* Every actual closure step decreases its explicit finite work budget. *)
open Con_leche;;
open Source_hoist_walk;;
let SOURCE_H_BUDGET_ARITH = prove
 (`!a degree e r. e<=degree ==> SUC(a+e+r)<=(a+SUC degree)+SUC r`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES;LE_SUC;ADD_ASSOC] THEN
  ONCE_REWRITE_TAC[LE] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[LE_ADD_RCANCEL;LE_ADD_LCANCEL]);;
let SOURCE_H_SKIP_MEASURE = prove
 (`!i degree target k rest. source_hMeasure i degree target rest<source_hMeasure i degree target(CONS k rest)`,
  REWRITE_TAC[SOURCE_H_MEASURE;LENGTH;ADD_CLAUSES;LT_SUC_LE;LE_REFL]);;
let SOURCE_H_VISIT_MEASURE = prove
 (`!i degree target k (rest:num list) (edges:num->num list). k<LENGTH target /\ source_hPending i(source_hAt target k) /\ LENGTH(edges k)<=degree ==>
   source_hMeasure i degree(source_hMark target k i)(APPEND(REVERSE(edges k))rest)<source_hMeasure i degree target(CONS k rest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_H_MEASURE] THEN
  SUBGOAL_THEN `source_hRemaining i target=SUC(source_hRemaining i(source_hMark target k i))` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_H_MARK_DECREASES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_H_MEASURE;LENGTH;LENGTH_APPEND;LENGTH_REVERSE;GSYM LE_SUC_LT] THEN
  MP_TAC(SPECL[`source_hRemaining i(source_hMark target k i)*SUC degree`;`degree:num`;`LENGTH((edges:num->num list)k)`;`LENGTH(rest:num list)`]SOURCE_H_BUDGET_ARITH) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES;ADD_ASSOC]);;
let source_hoist_measure_theorems = [
 "SOURCE_H_BUDGET_ARITH",SOURCE_H_BUDGET_ARITH;
 "SOURCE_H_SKIP_MEASURE",SOURCE_H_SKIP_MEASURE;
 "SOURCE_H_VISIT_MEASURE",SOURCE_H_VISIT_MEASURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST MEASURE VERIFIED] %s\n%!" name)source_hoist_measure_theorems;;
