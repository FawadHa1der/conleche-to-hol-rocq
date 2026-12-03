(* The capture-avoiding substitution used by the actual projection-body
   generator agrees with kernel substitution on free-variable-free input.
   Its interpretation and grading therefore use the exact inserted value. *)
open Con_leche;;
open Source_projection_syntax;;
open Source_defeq_body;;
open Graded_context;;
let SOURCE_LIFT_LOOSE_NO_FVAR = prove
 (`!e amount cutoff. ~source_hasFvar e ==>
   source_liftLoose amount cutoff e=liftN amount cutoff e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES;SOURCE_LIFT_LOOSE;liftN] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[NOT_LT]);;
let SOURCE_INSTANTIATE1_LIFT_NO_FVAR = prove
 (`!e value depth. ~source_hasFvar e /\ ~source_hasFvar value ==>
   source_instantiate1Lift e value depth=inst e value depth`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES;SOURCE_INSTANTIATE1_LIFT;inst] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_LIFT_LOOSE_NO_FVAR] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[NOT_LT;LE_LT;LT_REFL;LT_TRANS]);;
let SOURCE_INSTANTIATE1_LIFT_READING = prove
 (`!e value depth S cval env phi rho.
   ~source_hasFvar e /\ ~source_hasFvar value ==>
   interp S cval env(source_instantiate1Lift e value depth)phi rho=
   interp S cval env e phi
    (instE(interp S cval env value phi(shiftE depth 0 rho))depth rho)`,
  SIMP_TAC[SOURCE_INSTANTIATE1_LIFT_NO_FVAR;INTERP_INST]);;
let SOURCE_INSTANTIATE1_LIFT_GRADING = prove
 (`!e value depth S cval env phi rho.
   ~source_hasFvar e /\ ~source_hasFvar value /\
   GradedDenoted S cval env value phi(shiftE depth 0 rho) ==>
   (GradedDenoted S cval env(source_instantiate1Lift e value depth)phi rho <=>
    GradedDenoted S cval env e phi
     (instE(interp S cval env value phi(shiftE depth 0 rho))depth rho))`,
  SIMP_TAC[SOURCE_INSTANTIATE1_LIFT_NO_FVAR;GRADED_INST]);;
let source_projection_lift_reading_theorems=[
 "SOURCE_LIFT_LOOSE_NO_FVAR",SOURCE_LIFT_LOOSE_NO_FVAR;
 "SOURCE_INSTANTIATE1_LIFT_NO_FVAR",SOURCE_INSTANTIATE1_LIFT_NO_FVAR;
 "SOURCE_INSTANTIATE1_LIFT_READING",SOURCE_INSTANTIATE1_LIFT_READING;
 "SOURCE_INSTANTIATE1_LIFT_GRADING",SOURCE_INSTANTIATE1_LIFT_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION LIFT READING VERIFIED] %s\n%!" name)source_projection_lift_reading_theorems;;
