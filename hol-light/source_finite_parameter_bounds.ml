(* Finite assembly retains the same finite parameter interval. Equality
   uses only reached row positions, including the empty family case. *)
open Con_leche;;
open Source_recursive_finite_bounds;;
open Source_parameter_bound_transport;;
let SOURCE_FINITE_BOUND_CONG = prove
 (`!n S f g. (!i. i<n ==> f i=g i) ==> source_finiteBound S n f=source_finiteBound S n g`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[SOURCE_FINITE_BOUND];
    SUBGOAL_THEN `(f:num->V)n=g n /\ source_finiteBound S n f=source_finiteBound S n g`
     STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[LT];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT]];
      ASM_REWRITE_TAC[SOURCE_FINITE_BOUND]]]);;
let SOURCE_FINITE_PARAMETER_BOUND = prove
 (`!S n np d B. (!i. i<n ==> source_parameterBound np d(B i)) ==>
   source_parameterBound np d(\rho. source_finiteBound S n(\i. B i rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PARAMETER_BOUND] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FINITE_BOUND_CONG THEN ASM_MESON_TAC[]);;
let source_finite_parameter_bounds_theorems=[
 "SOURCE_FINITE_BOUND_CONG",SOURCE_FINITE_BOUND_CONG;
 "SOURCE_FINITE_PARAMETER_BOUND",SOURCE_FINITE_PARAMETER_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FINITE PARAMETER BOUNDS VERIFIED] %s\n%!" name)source_finite_parameter_bounds_theorems;;
