(* All sixteen pinned built-ins use constructed graded model readings. *)
open Con_leche;;
open Graded_kernel;;
open Source_basis_stage;;
open Source_basis_grading;;
open Source_value_scope;;
open Source_basis_scope;;
open Source_zero_grading;;
open Source_nat_grading;;
open Source_eq_grading;;
open Source_quot_grading;;
let SOURCE_BASIS_READING = new_recursive_definition basis_kind_RECURSION
 `(!S cval. source_basisReading BasisEq S cval=e_recVal S cval) /\
  (!S cval. source_basisReading BasisNat S cval=n_recVal S cval) /\
  (!S cval. source_basisReading BasisEmpty S cval=extend_cval emptyRecName (\psi. st_pt S) (z_emptyVal S cval)) /\
  (!S cval. source_basisReading BasisFalse S cval=extend_cval falseRecName (\psi. st_pt S) (z_falseVal S cval)) /\
  (!S cval. source_basisReading BasisQuot S cval=q_soundVal S cval)`;;
let SOURCE_BASIS_GRADED = prove
 (`!kind S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env kind=INR out ==>
    GradedEnvModel S out (source_basisReading kind S cval)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REWRITE_TAC[SOURCE_BASIS_READING] THEN
  MESON_TAC[SOURCE_EQ_BASIS_GRADED; SOURCE_NAT_BASIS_GRADED; SOURCE_EMPTY_BASIS_GRADED;
    SOURCE_FALSE_BASIS_GRADED; SOURCE_QUOT_BASIS_GRADED]);;
let SOURCE_BASIS_GRADED_SCOPED = prove
 (`!kind S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
    source_checkBasis env kind=INR out ==> GradedEnvModel S out (source_basisReading kind S cval) /\ source_envScoped out`,
  MESON_TAC[SOURCE_BASIS_GRADED; SOURCE_BASIS_SCOPE]);;
let SOURCE_BASIS_FROM_EMPTY = prove
 (`!kind S cval out. SetTheory S /\ source_checkBasis Env_empty kind=INR out ==>
    GradedEnvModel S out (source_basisReading kind S cval) /\ source_envScoped out`,
  MESON_TAC[SOURCE_BASIS_GRADED_SCOPED; SOURCE_GRADED_EMPTY; SOURCE_SCOPE_EMPTY]);;
let source_basis_model_theorems = [
 "SOURCE_BASIS_GRADED",SOURCE_BASIS_GRADED;
 "SOURCE_BASIS_GRADED_SCOPED",SOURCE_BASIS_GRADED_SCOPED;
 "SOURCE_BASIS_FROM_EMPTY",SOURCE_BASIS_FROM_EMPTY];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS MODEL VERIFIED] %s\n%!" name) source_basis_model_theorems;;
