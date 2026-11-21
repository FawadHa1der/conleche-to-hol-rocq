(* The actual hole lookup splits at the root frame boundary. Above it,
   lookup selects exactly the reversed ancestor stack used by owner(). *)
open Con_leche;;
open Source_recursive_group_occurrences;;
open Source_recursive_occurrence_slots;;
open Source_recursive_root_occurrences;;
let SOURCE_NEST_ANCESTOR_LOOKUP = prove
 (`!ctx prog i. source_nestHoleAt ctx prog(source_hiAt ctx 0+i)=source_nthOption(REVERSE prog)i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT;SOURCE_HI_AT;ADD_CLAUSES] THEN
  REWRITE_TAC[GSYM ADD_ASSOC;LE_ADD;ADD_SUB2;SOURCE_NTH_APPEND_SPLIT;SOURCE_ROOT_HOLES_LENGTH;
    GSYM NOT_LE;LE_ADD;ADD_SUB2]);;
let SOURCE_NEST_HOLE_CASES = prove
 (`!ctx prog slot h. source_nestHoleAt ctx prog slot=SOME h ==>
   (slot<source_hiAt ctx 0 /\ source_nestHoleAt ctx[]slot=SOME h) \/
   (?i. slot=source_hiAt ctx 0+i /\ i<LENGTH prog /\ source_nthOption(REVERSE prog)i=SOME h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `slot<source_hiAt ctx 0` THENL
   [ASM_MESON_TAC[SOURCE_NEST_ROOT_LOOKUP];
    DISJ2_TAC THEN EXISTS_TAC `slot-source_hiAt ctx 0` THEN
    SUBGOAL_THEN `slot=source_hiAt ctx 0+(slot-source_hiAt ctx 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_LT;SUB_ADD;ADD_SYM];ALL_TAC] THEN
    SUBGOAL_THEN `source_nthOption(REVERSE(prog:source_nest_hole list))(slot-source_hiAt ctx 0)=SOME h` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NEST_ANCESTOR_LOOKUP];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_REVERSE]]]);;
let source_positivity_hole_cases_theorems=[
 "SOURCE_NEST_ANCESTOR_LOOKUP",SOURCE_NEST_ANCESTOR_LOOKUP;
 "SOURCE_NEST_HOLE_CASES",SOURCE_NEST_HOLE_CASES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY HOLE CASES VERIFIED] %s\n%!" name)source_positivity_hole_cases_theorems;;
