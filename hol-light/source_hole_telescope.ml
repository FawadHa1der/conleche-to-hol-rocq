(* Closing a source telescope preserves the actual no-occurrence checks.
   Free-variable positions reverse on closing; each field then shifts the
   closed hole mask by one binder. Both source variable bounds are retained. *)
open Con_leche;;
open Source_syntax;;
open Source_identity_reduction;;
open Source_nest_syntax;;
open Source_hole_frames;;
open Source_hole_closing;;
open Source_nonrecursive_fields;;
let SOURCE_CLOSED_HOLES_SHIFT = prove
 (`!d lo hi. hi<=d ==> source_closedHoles(SUC d)lo hi=source_shiftHole(source_closedHoles d lo hi)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLOSED_HOLES;SOURCE_SHIFT_HOLE;SUC_SUB1;SUB_0] THEN ASM_MESON_TAC[NOT_LT];
    REWRITE_TAC[SOURCE_CLOSED_HOLES;SOURCE_SHIFT_HOLE;LT_SUC;SUC_SUB1;SOURCE_SUB_ASSOC;ADD_CLAUSES;ONE;SUB_SUC]]);;
let SOURCE_READ_FIELDS = new_recursive_definition list_RECURSION
 `(!d. source_readFields d []=[]) /\
  (!A fs d. source_readFields d(CONS A fs)=CONS(source_readAt d A)(source_readFields(SUC d)fs))`;;
let SOURCE_RAW_NO_HOLE_FIELDS = new_recursive_definition list_RECURSION
 `(!names lo hi d. source_rawNoHoleFields names lo hi d [] <=> T) /\
  (!A fs names lo hi d. source_rawNoHoleFields names lo hi d(CONS A fs) <=>
   source_fvarRange A<=d /\ source_bvarBound A=0 /\ ~source_nestOcc names lo hi A /\
   source_rawNoHoleFields names lo hi(SUC d)fs)`;;
let SOURCE_READ_FIELDS_LENGTH = prove
 (`!fs d. LENGTH(source_readFields d fs)=LENGTH fs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS;LENGTH]);;
let SOURCE_AFTER_CLOSED_HOLES = prove
 (`!fs d lo hi. hi<=d ==>
   source_afterHoles(source_closedHoles d lo hi)fs=source_closedHoles(d+LENGTH fs)lo hi`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_AFTER_HOLES;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM SOURCE_CLOSED_HOLES_SHIFT] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`lo:num`;`hi:num`]) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL [ASM_MESON_TAC[LE];MESON_TAC[]]);;
let SOURCE_READ_FIELDS_NO_HOLES = prove
 (`!fs d names lo hi. hi<=d /\ source_rawNoHoleFields names lo hi d fs ==>
   source_teleNoHoles(source_closedHoles d lo hi)(source_readFields d fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_TELE_NO_HOLES;SOURCE_RAW_NO_HOLE_FIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GSYM SOURCE_CLOSED_HOLES_SHIFT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE]]);;
let SOURCE_READ_RESULTS_NO_HOLES = prove
 (`!es d names lo hi.
   ALL(\e. source_fvarRange e<=d /\ source_bvarBound e=0 /\ ~source_nestOcc names lo hi e)es ==>
   ALL(source_noHoles(source_closedHoles d lo hi))(MAP(source_readAt d)es)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_READ_CTOR_NO_HOLES = prove
 (`!fs es d names lo hi. hi<=d /\ source_rawNoHoleFields names lo hi d fs /\
   ALL(\e. source_fvarRange e<=d+LENGTH fs /\ source_bvarBound e=0 /\ ~source_nestOcc names lo hi e)es ==>
   source_teleNoHoles(source_closedHoles d lo hi)(source_readFields d fs) /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(source_readFields d fs)))
    (MAP(source_readAt(d+LENGTH fs))es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_FIELDS_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
    MATCH_MP_TAC SOURCE_READ_RESULTS_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[]]);;
let source_hole_telescope_theorems = [
 "SOURCE_CLOSED_HOLES_SHIFT",SOURCE_CLOSED_HOLES_SHIFT;
 "SOURCE_READ_FIELDS_LENGTH",SOURCE_READ_FIELDS_LENGTH;
 "SOURCE_AFTER_CLOSED_HOLES",SOURCE_AFTER_CLOSED_HOLES;
 "SOURCE_READ_FIELDS_NO_HOLES",SOURCE_READ_FIELDS_NO_HOLES;
 "SOURCE_READ_RESULTS_NO_HOLES",SOURCE_READ_RESULTS_NO_HOLES;
 "SOURCE_READ_CTOR_NO_HOLES",SOURCE_READ_CTOR_NO_HOLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE TELESCOPE VERIFIED] %s\n%!" name)source_hole_telescope_theorems;;
