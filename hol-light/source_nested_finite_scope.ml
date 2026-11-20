(* A closed source reading ignores out-of-scope base slots. Together
   with U4 this leaves precisely the root parameters and prior ordinary
   fields, including when a container is read beneath more binders. *)
open Con_leche;;
open Source_masked_telescope_bounds;;
open Source_hole_closing;;
open Source_recursive_field_agreement;;
let SOURCE_SCOPED_READING_NO_OUTER = prove
 (`!e d. source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   source_noHoles(\i. d<=i)(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THEN
  MATCH_MP_TAC SOURCE_CLOSE_NO_HOLES THEN MAP_EVERY EXISTS_TAC[`[]:kname list`;`0`;`0`] THEN
  ASM_REWRITE_TAC[SOURCE_NEST_OCC_EMPTY;LE_REFL;LT;ADD_CLAUSES] THEN
  ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;NOT_LE]);;
let SOURCE_MASKED_PARAMETER_INDEX = prove
 (`!np k l i. l<=i ==>
   ((k<=i-l /\ i-l<np+k) <=> (l+k<=i /\ i<np+k+l))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ADD_SUB2;LE_ADD_LCANCEL] THEN
  SUBGOAL_THEN `np+k+l=l+(np+k)` SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC(AC ADD_AC `np+k+l=l+(np+k)`);REWRITE_TAC[LT_ADD_LCANCEL]]);;
let SOURCE_MASKED_PARAMETER_AGREEMENT = prove
 (`!np k l ord rho rho'. source_maskedTelescopeAgree(\i. k<=i /\ i<np+k)ord l rho rho' ==>
   !i. (np+k+l)-np<=i /\ i<np+k+l ==> (rho:num->V)i=rho' i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[GSYM ADD_ASSOC;ADD_SUB2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l<=i` ASSUME_TAC THENL [ASM_MESON_TAC[LE_ADD;ADD_SYM;LE_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `k<=i-l /\ i-l<np+k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_MASKED_PARAMETER_INDEX] THEN ASM_MESON_TAC[ADD_SYM];
    ASM_MESON_TAC[SOURCE_MASKED_TELESCOPE_AGREE]]);;
let SOURCE_MASKED_FINITE_AGREEMENT = prove
 (`!np k l ord rho rho'. source_maskedTelescopeAgree(\i. k<=i /\ i<np+k)ord l rho rho' ==>
   source_agreeOff(\i. source_closedHoles(np+k+l)np(np+k)i \/
     ((?j. j<l /\ ~ord j /\ i=l-1-j) \/ np+k+l<=i))rho rho'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_AGREE_OFF;SOURCE_CLOSED_HOLES_FIELDS] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i<l` THENL
   [SUBGOAL_THEN `(ord:num->bool)(l-1-i)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX];
      ASM_MESON_TAC[SOURCE_MASKED_TELESCOPE_AGREE]];
    SUBGOAL_THEN `l<=i /\ l+k<=i /\ i<np+k+l` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_LT;NOT_LE];ALL_TAC] THEN
    SUBGOAL_THEN `k<=i-l /\ i-l<np+k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SOURCE_MASKED_PARAMETER_INDEX];
      ASM_MESON_TAC[SOURCE_MASKED_TELESCOPE_AGREE]]]);;
let source_nested_finite_scope_theorems=[
 "SOURCE_SCOPED_READING_NO_OUTER",SOURCE_SCOPED_READING_NO_OUTER;
 "SOURCE_MASKED_PARAMETER_INDEX",SOURCE_MASKED_PARAMETER_INDEX;
 "SOURCE_MASKED_PARAMETER_AGREEMENT",SOURCE_MASKED_PARAMETER_AGREEMENT;
 "SOURCE_MASKED_FINITE_AGREEMENT",SOURCE_MASKED_FINITE_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED FINITE SCOPE VERIFIED] %s\n%!" name)source_nested_finite_scope_theorems;;
