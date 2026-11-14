(* Ordinary-slot agreement allows arbitrary changes to recursive fields and
   candidate holes, exactly where the executed U4/no-occurrence checks allow. *)
open Con_leche;;
open Source_hole_assignments;;
open Source_hole_telescope;;
open Source_recursive_telescope_bounds;;
open Source_recursive_unused_reading;;
let SOURCE_NO_HOLES_LOOSE = prove
 (`!e p i. source_noHoles p e /\ p i ==> ~source_hasLooseBVar i e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NO_HOLES;SOURCE_HAS_LOOSE_BVAR] THEN
  ASM_MESON_TAC[SOURCE_SHIFT_HOLE]);;
let SOURCE_CLOSED_HOLES_FIELDS = prove
 (`!l np k i. source_closedHoles(np+k+l)np(np+k)i <=> l<=i /\ i<l+k`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES;SOURCE_CLOSED_HOLES_PREFIX;LE_0];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `np+k<=np+k+l` ASSUME_TAC THENL
   [MESON_TAC[LE_ADD;ADD_ASSOC];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLOSED_HOLES_SHIFT] THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE;CONJUNCT1 LE;NOT_SUC;LE_SUC;LT_SUC;ADD_CLAUSES]);;
let SOURCE_TELESCOPE_AGREE_IGNORED = prove
 (`!np k l ord rho rho'. source_telescopeAgree k ord l rho rho' ==>
   source_agreeOff(\i. source_closedHoles(np+k+l)np(np+k)i \/
     (?j. j<l /\ ~ord j /\ i=l-1-j))rho rho'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_AGREE;SOURCE_AGREE_OFF;SOURCE_CLOSED_HOLES_FIELDS] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i<l` THENL
   [SUBGOAL_THEN `(ord:num->bool)(l-1-i)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX];
      ASM_MESON_TAC[]];
    ASM_MESON_TAC[NOT_LT]]);;
let SOURCE_U4_ORDINARY_FIELD_READING = prove
 (`!S cval env phi np k l ord e rho rho'.
   source_noHoles(source_closedHoles(np+k+l)np(np+k))(source_readAt(np+k+l)e) /\
   source_noHoles(\i. ?j. j<l /\ ~ord j /\ i=l-1-j)(source_readAt(np+k+l)e) /\
   source_telescopeAgree k ord l rho rho' ==>
   interp S cval env(source_readAt(np+k+l)e)phi rho=
    interp S cval env(source_readAt(np+k+l)e)phi rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN
  EXISTS_TAC `\i. source_closedHoles(np+k+l)np(np+k)i \/ (?j. j<l /\ ~ord j /\ i=l-1-j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_UNUSED_READING THEN REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NO_HOLES_LOOSE];
    MATCH_MP_TAC SOURCE_TELESCOPE_AGREE_IGNORED THEN ASM_REWRITE_TAC[]]);;
let source_recursive_field_agreement_theorems = [
 "SOURCE_NO_HOLES_LOOSE",SOURCE_NO_HOLES_LOOSE;
 "SOURCE_CLOSED_HOLES_FIELDS",SOURCE_CLOSED_HOLES_FIELDS;
 "SOURCE_TELESCOPE_AGREE_IGNORED",SOURCE_TELESCOPE_AGREE_IGNORED;
 "SOURCE_U4_ORDINARY_FIELD_READING",SOURCE_U4_ORDINARY_FIELD_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE FIELD AGREEMENT VERIFIED] %s\n%!" name)source_recursive_field_agreement_theorems;;
