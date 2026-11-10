(* Derived fuel reaches the empty stack: no truncated closure is accepted. *)
open Con_leche;;
open Source_hoist_walk;;
open Source_hoist_measure;;
let SOURCE_ALL_REVERSE = prove
 (`!xs P. ALL P(REVERSE(xs:A list)) <=> ALL P xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[REVERSE;ALL_APPEND;ALL] THEN MESON_TAC[]);;
let SOURCE_H_SMALLER_BUDGET = prove
 (`!a b f. a<b /\ b<=SUC f ==> a<=f`,
  MESON_TAC[LTE_TRANS;LT_SUC_LE]);;
let SOURCE_H_ADEQUATE = prove
 (`!fuel i edges degree size target stack.
   (!k. k<size ==> ALL(\n. n<size)(edges k) /\ LENGTH(edges k)<=degree) /\
   LENGTH target=size /\ ALL(\n. n<size)stack /\ source_hMeasure i degree target stack<=fuel ==>
   source_hRun i edges target stack(source_hWalkFuel fuel i edges target stack)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `h:num`(X_CHOOSE_THEN `t:num list` SUBST1_TAC))
     (ISPEC `stack:num list`(cases "list")) THEN STRIP_TAC THENL
     [REWRITE_TAC[SOURCE_H_WALK_FUEL] THEN MATCH_ACCEPT_TAC(CONJUNCT1 SOURCE_H_RUN_RULES);
      UNDISCH_TAC `source_hMeasure i degree target (CONS (h:num)(t:num list))<=0` THEN
      REWRITE_TAC[SOURCE_H_MEASURE;LENGTH;ADD_CLAUSES;LE;NOT_SUC]];
    REPEAT GEN_TAC THEN DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `h:num`(X_CHOOSE_THEN `t:num list` SUBST1_TAC))
     (ISPEC `stack:num list`(cases "list")) THEN STRIP_TAC THENL
     [REWRITE_TAC[SOURCE_H_WALK_FUEL] THEN MATCH_ACCEPT_TAC(CONJUNCT1 SOURCE_H_RUN_RULES);ALL_TAC] THEN
    SUBGOAL_THEN `h<size /\ ALL(\n. n<size)(t:num list)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_H_WALK_FUEL] THEN ASM_CASES_TAC `source_hPending i(source_hAt target h)` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC(el 2(CONJUNCTS SOURCE_H_RUN_RULES)) THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`edges:num->num list`;`degree:num`;`size:num`;
       `source_hMark (target:(num option)list)(h:num)(i:num)`;`APPEND(REVERSE((edges:num->num list)(h:num)))(t:num list)`]) THEN
      ASM_REWRITE_TAC[SOURCE_H_MARK_LENGTH;ALL_APPEND;SOURCE_ALL_REVERSE] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
      MATCH_MP_TAC SOURCE_H_SMALLER_BUDGET THEN EXISTS_TAC `source_hMeasure i degree target(CONS h(t:num list))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_H_VISIT_MEASURE THEN ASM_MESON_TAC[];
      MATCH_MP_TAC(el 1(CONJUNCTS SOURCE_H_RUN_RULES)) THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`i:num`;`edges:num->num list`;`degree:num`;`size:num`;`target:(num option)list`;`t:num list`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SOURCE_H_SMALLER_BUDGET THEN EXISTS_TAC `source_hMeasure i degree target(CONS h(t:num list))` THEN
      ASM_REWRITE_TAC[SOURCE_H_SKIP_MEASURE]]]);;
let SOURCE_H_WALK = new_definition
 `source_hWalk i degree edges target stack=source_hWalkFuel(source_hMeasure i degree target stack)i edges target stack`;;
let SOURCE_H_COMPLETE = prove
 (`!i edges degree size target stack.
   (!k. k<size ==> ALL(\n. n<size)(edges k) /\ LENGTH(edges k)<=degree) /\
   LENGTH target=size /\ ALL(\n. n<size)stack ==>
   source_hRun i edges target stack(source_hWalk i degree edges target stack)`,
  REWRITE_TAC[SOURCE_H_WALK] THEN MESON_TAC[SOURCE_H_ADEQUATE;LE_REFL]);;
let source_hoist_adequacy_theorems = [
 "SOURCE_ALL_REVERSE",SOURCE_ALL_REVERSE;
 "SOURCE_H_SMALLER_BUDGET",SOURCE_H_SMALLER_BUDGET;
 "SOURCE_H_ADEQUATE",SOURCE_H_ADEQUATE;
 "SOURCE_H_COMPLETE",SOURCE_H_COMPLETE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST ADEQUACY VERIFIED] %s\n%!" name)source_hoist_adequacy_theorems;;
