(* Root member occurrences are unchanged by the source's appended
   enclosing-frame table.  Empty-frame truncation cannot select a cached
   frame hole in place of a root member. *)
open Con_leche;;
open Source_known_variables;;
open Source_recursive_frame_shift;;
let SOURCE_NEST_ROOT_LOOKUP = prove
 (`!ctx prog i. i<source_hiAt ctx 0 ==>
   source_nestHoleAt ctx prog i=source_nestHoleAt ctx [] i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NTH_OPTION_APPEND_LEFT THEN
  ASM_SIMP_TAC[SOURCE_ROOT_HOLES_LENGTH;SOURCE_BULK_SUB_LT]);;
let SOURCE_OCCURRENCE_BASE_EXTEND = prove
 (`!ctx prog i arity. source_closedOccurrence ctx [](source_hiAt ctx 0)i arity ==>
   source_closedOccurrence ctx prog(source_hiAt ctx 0)i arity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:source_nest_hole` THEN
  ASM_SIMP_TAC[SOURCE_NEST_ROOT_LOOKUP;SOURCE_LAST_INDEX_BOUND]);;
let SOURCE_CLOSED_REVERSE_ADD = prove
 (`!d n i. i<d ==> (d+n)-1-(i+n)=d-1-i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM SOURCE_SUB_ASSOC] THEN
  ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SUB]);;
let SOURCE_OCCURRENCE_BASE_DROP = prove
 (`!ctx prog i arity. LENGTH prog<=i /\
   source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog))i arity ==>
   source_closedOccurrence ctx [](source_hiAt ctx 0)(i-LENGTH prog)arity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j. i=j+LENGTH(prog:source_nest_hole list)`
    (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `i-LENGTH(prog:source_nest_hole list)` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUB_ADD THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=source_hiAt ctx 0+LENGTH prog`
    ASSUME_TAC THENL [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  UNDISCH_TAC `source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog))(j+LENGTH prog)arity` THEN
  ASM_REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE;LT_ADD_RCANCEL;ADD_SUB] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:source_nest_hole` THEN CONJ_TAC THENL
   [ALL_TAC;ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(source_hiAt ctx 0+LENGTH(prog:source_nest_hole list))-1-(j+LENGTH prog)=source_hiAt ctx 0-1-j`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_CLOSED_REVERSE_ADD THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestHoleAt ctx prog(source_hiAt ctx 0-1-j)=SOME h` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`source_hiAt ctx 0-1-j`]SOURCE_NEST_ROOT_LOOKUP) THEN
  ANTS_TAC THENL [MATCH_MP_TAC SOURCE_LAST_INDEX_BOUND THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;

let source_recursive_root_occurrences_theorems = [
 "SOURCE_NEST_ROOT_LOOKUP",SOURCE_NEST_ROOT_LOOKUP;
 "SOURCE_OCCURRENCE_BASE_EXTEND",SOURCE_OCCURRENCE_BASE_EXTEND;
 "SOURCE_CLOSED_REVERSE_ADD",SOURCE_CLOSED_REVERSE_ADD;
 "SOURCE_OCCURRENCE_BASE_DROP",SOURCE_OCCURRENCE_BASE_DROP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE ROOT OCCURRENCES VERIFIED] %s\n%!" name)source_recursive_root_occurrences_theorems;;
