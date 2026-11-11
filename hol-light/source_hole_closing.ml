(* The actual source no-occurrence guard supplies semantic hole independence
   after free variables are closed. Both variable bounds are retained. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_hole_frames;;
let SOURCE_HOLE_BOUND_SHIFT = prove
 (`!p k. (!i. i<k ==> ~p i) ==> !i. i<SUC k ==> ~source_shiftHole p i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE;LT_SUC]);;
let SOURCE_HOLE_FREE_SHIFT = prove
 (`!p d lo hi k. (!i. i<d /\ ~(lo<=i /\ i<hi) ==> ~p(k+(d-1-i))) ==>
   !i. i<d /\ ~(lo<=i /\ i<hi) ==> ~source_shiftHole p(SUC k+(d-1-i))`,
  REWRITE_TAC[ADD_CLAUSES;SOURCE_SHIFT_HOLE]);;
let SOURCE_CLOSE_NO_HOLES = prove
 (`!e names lo hi d k p. source_fvarRange e<=d /\ source_bvarBound e<=k /\ ~source_nestOcc names lo hi e /\
   (!i. i<k ==> ~p i) /\ (!i. i<d /\ ~(lo<=i /\ i<hi) ==> ~p(k+(d-1-i))) ==>
   source_noHoles p(source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE;SOURCE_NEST_OCC;
   SOURCE_CLOSEN;SOURCE_NO_HOLES;DE_MORGAN_THM;LE_0;LE_SUC_LT] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`names:kname list`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_HOLE_BOUND_SHIFT;
   REWRITE_RULE[DE_MORGAN_THM] SOURCE_HOLE_FREE_SHIFT]);;
let SOURCE_CLOSED_HOLES = new_definition
 `source_closedHoles d lo hi j <=> j<d /\ lo<=d-1-j /\ d-1-j<hi`;;
let SOURCE_HOLE_REVERSE_INDEX = prove
 (`!i d. i<d ==> d-1-(d-1-i)=i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT_EXISTS] THEN DISCH_THEN(CHOOSE_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ADD_SUC;SUC_SUB1;ADD_SUB2;ADD_SUB]);;
let SOURCE_READ_NO_HOLES = prove
 (`!e names lo hi d. source_fvarRange e<=d /\ source_bvarBound e=0 /\ ~source_nestOcc names lo hi e ==>
   source_noHoles(source_closedHoles d lo hi)(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THEN
  MATCH_MP_TAC SOURCE_CLOSE_NO_HOLES THEN MAP_EVERY EXISTS_TAC[`names:kname list`;`lo:num`;`hi:num`] THEN
  ASM_REWRITE_TAC[LE_REFL;LT;ADD_CLAUSES] THEN
  REWRITE_TAC[SOURCE_CLOSED_HOLES] THEN MESON_TAC[SOURCE_HOLE_REVERSE_INDEX]);;
let SOURCE_READ_CONSTANT_OFF_HOLES = prove
 (`!e names lo hi d S cval env phi r. source_fvarRange e<=d /\ source_bvarBound e=0 /\
   ~source_nestOcc names lo hi e /\ source_agreesOff r(source_closedHoles d lo hi) ==>
   source_constOn S cval env phi r(source_readAt d e)`,
  MESON_TAC[SOURCE_READ_NO_HOLES;SOURCE_CONST_ON_NO_HOLES]);;
let source_hole_closing_theorems = [
 "SOURCE_HOLE_BOUND_SHIFT",SOURCE_HOLE_BOUND_SHIFT;
 "SOURCE_HOLE_FREE_SHIFT",SOURCE_HOLE_FREE_SHIFT;
 "SOURCE_CLOSE_NO_HOLES",SOURCE_CLOSE_NO_HOLES;
 "SOURCE_HOLE_REVERSE_INDEX",SOURCE_HOLE_REVERSE_INDEX;
 "SOURCE_READ_NO_HOLES",SOURCE_READ_NO_HOLES;
 "SOURCE_READ_CONSTANT_OFF_HOLES",SOURCE_READ_CONSTANT_OFF_HOLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE CLOSING VERIFIED] %s\n%!" name)source_hole_closing_theorems;;
