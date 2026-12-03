(* The actual projection-body substitution keeps intermediate constructor
   telescopes free of source free variables. *)
open Con_leche;;
open Source_projection_syntax;;
open Source_defeq_body;;
let SOURCE_LIFT_LOOSE_HAS_FVAR = prove
 (`!e amount cutoff.
   (source_hasFvar(source_liftLoose amount cutoff e) <=> source_hasFvar e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LIFT_LOOSE;SOURCE_HAS_FVAR_CLAUSES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES]) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES]));;
let SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS = prove
 (`!e value depth. ~source_hasFvar e /\ ~source_hasFvar value ==>
   ~source_hasFvar(source_instantiate1Lift e value depth)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATE1_LIFT;SOURCE_HAS_FVAR_CLAUSES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES;SOURCE_LIFT_LOOSE_HAS_FVAR]) THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_LIFT_LOOSE_HAS_FVAR] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR_CLAUSES;
    SOURCE_LIFT_LOOSE_HAS_FVAR]) THEN ASM_MESON_TAC[]);;
let source_projection_lift_scope_theorems=[
 "SOURCE_LIFT_LOOSE_HAS_FVAR",SOURCE_LIFT_LOOSE_HAS_FVAR;
 "SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS",SOURCE_INSTANTIATE1_LIFT_CLOSED_FVARS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION LIFT SCOPE VERIFIED] %s\n%!" name)source_projection_lift_scope_theorems;;
