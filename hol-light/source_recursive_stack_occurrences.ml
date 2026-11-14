(* At a walk's hole boundary, the semantic reversed coordinates read the
   actual stack followed by the reversed original member table. *)
open Con_leche;;
open Source_variable_context;;
open Source_hole_assignments;;
open Source_recursive_occurrence_slots;;
let SOURCE_REVERSE_NTH = prove
 (`!xs:A list. !i. i<LENGTH xs ==>
   source_nthOption xs(LENGTH xs-1-i)=source_nthOption(REVERSE xs)i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_REVERSE;SOURCE_LAST_INDEX_BOUND] THEN
  AP_TERM_TAC THEN MP_TAC(ISPECL[`REVERSE(xs:A list)`;`i:num`]SOURCE_EL_REVERSE) THEN
  ASM_REWRITE_TAC[LENGTH_REVERSE;REVERSE_REVERSE]);;
let SOURCE_CLOSED_LIST_POSITION = prove
 (`!xs:A list. !np i h.
   (i<np+LENGTH xs /\ np<=(np+LENGTH xs)-1-i /\
     source_nthOption xs((np+LENGTH xs)-1-i-np)=SOME h) <=>
   source_nthOption(REVERSE xs)i=SOME h`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(i<np+LENGTH(xs:A list) /\ np<=(np+LENGTH xs)-1-i) <=> i<LENGTH xs` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_CLOSED_HOLES_END;SOURCE_CLOSED_HOLES_PREFIX];ALL_TAC] THEN
  ASM_CASES_TAC `i<LENGTH(xs:A list)` THENL
   [SUBGOAL_THEN `(np+LENGTH(xs:A list))-1-i-np=LENGTH xs-1-i` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SUB];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_REVERSE_NTH];
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH_REVERSE] THEN ASM_MESON_TAC[distinctness "option"]]);;
let SOURCE_CLOSED_OCCURRENCE_STACK = prove
 (`!ctx prog i arity. source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog))i arity <=>
   ?h. source_nthOption(APPEND prog(REVERSE(source_rootHoles ctx)))i=SOME h /\
     arity+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))=
    source_ctxNumParams ctx+LENGTH(APPEND(source_rootHoles ctx)(REVERSE prog))` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;LENGTH_REVERSE;SOURCE_ROOT_HOLES_LENGTH;ADD_ASSOC];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE;SOURCE_NEST_HOLE_AT] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_CASES_TAC `source_ctxNumParams ctx<=(source_ctxNumParams ctx+LENGTH(APPEND(source_rootHoles ctx)(REVERSE prog)))-1-i` THENL
     [ALL_TAC;ASM_MESON_TAC[distinctness "option"]] THEN
    EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL[`APPEND(source_rootHoles ctx)(REVERSE prog)`;`source_ctxNumParams ctx`;`i:num`;`h:source_nest_hole`]SOURCE_CLOSED_LIST_POSITION) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE_REVERSE] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL[`APPEND(source_rootHoles ctx)(REVERSE prog)`;`source_ctxNumParams ctx`;`i:num`;`h:source_nest_hole`]SOURCE_CLOSED_LIST_POSITION) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND;REVERSE_REVERSE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `h:source_nest_hole` THEN ASM_REWRITE_TAC[]]);;
let source_recursive_stack_occurrences_theorems = [
 "SOURCE_REVERSE_NTH",SOURCE_REVERSE_NTH;
 "SOURCE_CLOSED_LIST_POSITION",SOURCE_CLOSED_LIST_POSITION;
 "SOURCE_CLOSED_OCCURRENCE_STACK",SOURCE_CLOSED_OCCURRENCE_STACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE STACK OCCURRENCES VERIFIED] %s\n%!" name)source_recursive_stack_occurrences_theorems;;
