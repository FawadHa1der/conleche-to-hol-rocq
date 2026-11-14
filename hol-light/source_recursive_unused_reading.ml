(* Closing eliminates free-variable nodes; the actual loose-slot test then
   characterizes every ignored slot required for a constant field reading. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_hole_frames;;
let SOURCE_UNUSED_SHIFT = prove
 (`!p P:num->bool. (!i. p i ==> P(SUC i)) ==> !i. source_shiftHole p i ==> P i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE]);;
let SOURCE_UNUSED_CLOSED_HOLES = prove
 (`!e d k p. (!i. p i ==> ~source_hasLooseBVar i(source_closeN d k e)) ==>
   source_noHoles p(source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_NO_HOLES;SOURCE_HAS_LOOSE_BVAR] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN
    TRY(INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE]) THEN ASM_MESON_TAC[]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_UNUSED_READING = prove
 (`!e d p. (!i. p i ==> ~source_hasLooseBVar i(source_readAt d e)) ==>
   source_noHoles p(source_readAt d e)`,
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_UNUSED_CLOSED_HOLES]);;
let source_recursive_unused_reading_theorems = [
 "SOURCE_UNUSED_SHIFT",SOURCE_UNUSED_SHIFT;
 "SOURCE_UNUSED_CLOSED_HOLES",SOURCE_UNUSED_CLOSED_HOLES;
 "SOURCE_UNUSED_READING",SOURCE_UNUSED_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE UNUSED READING VERIFIED] %s\n%!" name)source_recursive_unused_reading_theorems;;
