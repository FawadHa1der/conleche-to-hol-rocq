(* LIFO closure with a finite measure, matching the source while-loop. *)
open Con_leche;;
let SOURCE_H_PENDING = new_recursive_definition option_RECURSION
 `(!i. source_hPending i NONE <=> T) /\ (!i t. source_hPending i(SOME t) <=> i<t)`;;
let SOURCE_H_AT = new_recursive_definition list_RECURSION
 `(!k. source_hAt [] k=NONE) /\
  (!slot rest k. source_hAt(CONS slot rest)k=if k=0 then slot else source_hAt rest(PRE k))`;;
let SOURCE_H_REMAINING = new_recursive_definition list_RECURSION
 `(!i. source_hRemaining i []=0) /\
  (!slot rest i. source_hRemaining i(CONS slot rest)=if source_hPending i slot then SUC(source_hRemaining i rest) else source_hRemaining i rest)`;;
let SOURCE_H_MARK = new_recursive_definition list_RECURSION
 `(!k i. source_hMark [] k i=[]) /\
  (!slot rest k i. source_hMark(CONS slot rest)k i=if k=0 then CONS(SOME i)rest else CONS slot(source_hMark rest(PRE k)i))`;;
let SOURCE_H_MEASURE = new_definition
 `source_hMeasure i degree target stack=source_hRemaining i target*SUC degree+LENGTH stack`;;
let SOURCE_H_WALK_FUEL = new_recursive_definition num_RECURSION
 `(!i edges target stack. source_hWalkFuel 0 i edges target stack=target) /\
  (!fuel i edges target stack. source_hWalkFuel(SUC fuel)i edges target stack=match stack with [] -> target | CONS k rest ->
    if source_hPending i(source_hAt target k) then source_hWalkFuel fuel i edges(source_hMark target k i)(APPEND(REVERSE(edges k))rest)
    else source_hWalkFuel fuel i edges target rest)`;;
let SOURCE_H_RUN_RULES,SOURCE_H_RUN_INDUCT,SOURCE_H_RUN_CASES = new_inductive_definition
 `(!i edges target. source_hRun i edges target [] target) /\
  (!i edges target k rest final. ~source_hPending i(source_hAt target k) /\ source_hRun i edges target rest final ==>
    source_hRun i edges target(CONS k rest)final) /\
  (!i edges target k rest final. source_hPending i(source_hAt target k) /\
    source_hRun i edges(source_hMark target k i)(APPEND(REVERSE(edges k))rest)final ==>
    source_hRun i edges target(CONS k rest)final)`;;
let SOURCE_H_MARK_LENGTH = prove
 (`!target k i. LENGTH(source_hMark target k i)=LENGTH target`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_H_MARK;LENGTH] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]);;
let SOURCE_H_MARK_DECREASES = prove
 (`!target k i. k<LENGTH target /\ source_hPending i(source_hAt target k) ==>
   SUC(source_hRemaining i(source_hMark target k i))=source_hRemaining i target`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LT];
    INDUCT_TAC THEN REWRITE_TAC[SOURCE_H_MARK;SOURCE_H_AT;LENGTH;NOT_SUC;PRE;LT_SUC;LT_0] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_H_REMAINING;SOURCE_H_PENDING;LT_REFL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_H_RUN_LENGTH = prove
 (`!i edges target stack final. source_hRun i edges target stack final ==> LENGTH final=LENGTH target`,
  MATCH_MP_TAC SOURCE_H_RUN_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  SIMP_TAC[SOURCE_H_MARK_LENGTH]);;
let SOURCE_H_RUN_DETERMINISTIC = prove
 (`!i edges target stack final. source_hRun i edges target stack final ==>
   !other. source_hRun i edges target stack other ==> final=other`,
  MATCH_MP_TAC SOURCE_H_RUN_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ONCE_REWRITE_TAC[SOURCE_H_RUN_CASES] THEN REWRITE_TAC[distinctness "list";injectivity "list"] THEN MESON_TAC[];
    STRIP_TAC THEN X_GEN_TAC `other:(num option)list` THEN ONCE_REWRITE_TAC[SOURCE_H_RUN_CASES] THEN
    REWRITE_TAC[distinctness "list";injectivity "list"] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN X_GEN_TAC `other:(num option)list` THEN ONCE_REWRITE_TAC[SOURCE_H_RUN_CASES] THEN
    REWRITE_TAC[distinctness "list";injectivity "list"] THEN ASM_MESON_TAC[]]);;
let source_hoist_walk_theorems = [
 "SOURCE_H_MARK_LENGTH",SOURCE_H_MARK_LENGTH;
 "SOURCE_H_MARK_DECREASES",SOURCE_H_MARK_DECREASES;
 "SOURCE_H_RUN_LENGTH",SOURCE_H_RUN_LENGTH;
 "SOURCE_H_RUN_DETERMINISTIC",SOURCE_H_RUN_DETERMINISTIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOIST WALK VERIFIED] %s\n%!" name)source_hoist_walk_theorems;;
