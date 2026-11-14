(* The positivity walk's actual free-variable lookup and arity guard,
   expressed at the reversed bound-variable coordinates used by readAt.
   Advancing a telescope binder shifts precisely this predicate. *)
open Con_leche;;
open Source_nest_context;;
open Source_nest_frames;;
open Source_hole_closing;;
open Source_recursive_fields;;
let SOURCE_NEST_HOLE_RANGE = prove
 (`!ctx prog i h. source_nestHoleAt ctx prog i=SOME h ==>
   source_ctxNumParams ctx<=i /\ i<source_hiAt ctx(LENGTH prog)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_NTH_OPTION_RUN;
    LENGTH_APPEND;LENGTH_REVERSE;SOURCE_ROOT_HOLES_LENGTH;SOURCE_HI_AT] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_BULK_SUB_LT;ADD_ASSOC]);;
let SOURCE_CLOSED_OCCURRENCE = new_definition
 `source_closedOccurrence ctx prog d j n <=> j<d /\ ?h.
   source_nestHoleAt ctx prog(d-1-j)=SOME h /\
   n+LENGTH(source_keyArgs(source_holeKey h))=
     source_nestArity ctx(source_keyName(source_holeKey h))`;;
let SOURCE_CLOSED_OCCURRENCE_GUARD = prove
 (`!ctx prog d i h n. i<d /\ source_nestHoleAt ctx prog i=SOME h /\
   n+LENGTH(source_keyArgs(source_holeKey h))=
     source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   source_closedOccurrence ctx prog d(d-1-i)n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND];ALL_TAC] THEN EXISTS_TAC `h:source_nest_hole` THEN
  ASM_SIMP_TAC[SOURCE_HOLE_REVERSE_INDEX]);;
let SOURCE_CLOSED_OCCURRENCE_MASK = prove
 (`!ctx prog d j n. source_closedOccurrence ctx prog d j n ==>
   source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))j`,
  REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE;SOURCE_CLOSED_HOLES] THEN
  MESON_TAC[SOURCE_NEST_HOLE_RANGE]);;
let SOURCE_CLOSED_OCCURRENCE_SHIFT = prove
 (`!ctx prog d. source_hiAt ctx(LENGTH prog)<=d ==>
   source_closedOccurrence ctx prog(SUC d)=source_shiftOcc(source_closedOccurrence ctx prog d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE;SOURCE_SHIFT_OCC;SUC_SUB1;SUB_0] THEN
    ASM_MESON_TAC[SOURCE_NEST_HOLE_RANGE;NOT_LT;LET_TRANS];
    REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE;SOURCE_SHIFT_OCC;LT_SUC;SUC_SUB1;
      SOURCE_SUB_ASSOC;ADD_CLAUSES;ONE;SUB_SUC]]);;
let source_recursive_occurrence_slots_theorems = [
 "SOURCE_NEST_HOLE_RANGE",SOURCE_NEST_HOLE_RANGE;
 "SOURCE_CLOSED_OCCURRENCE_GUARD",SOURCE_CLOSED_OCCURRENCE_GUARD;
 "SOURCE_CLOSED_OCCURRENCE_MASK",SOURCE_CLOSED_OCCURRENCE_MASK;
 "SOURCE_CLOSED_OCCURRENCE_SHIFT",SOURCE_CLOSED_OCCURRENCE_SHIFT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE OCCURRENCE SLOTS VERIFIED] %s\n%!" name)source_recursive_occurrence_slots_theorems;;
