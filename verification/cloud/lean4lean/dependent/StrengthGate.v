(** A whole-history checking problem as subject expansion of one beta
    step. The reduct is freely chosen and is identical on success and
    failure. Raw reduction alone loses precisely the obligation encoded
    by the annotations. The usual typed subject reduction is unaffected. *)
From Joint Require Export StrengthCompile.
From Joint Require Import Injectivity NestRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.
Local Abbreviation inj := empty_injectivity.

Definition gatePlan ds U G T x y :=
  sanitize (compileBound ds U) (auditBody ds U (NestClassGuard.test G T x y)).

Definition gate ds U G T x y z :=
  let P := gatePlan ds U G T x y in NestClassGuard.guard P P z.

Theorem gatePlan_exact ds U G T x y :
  Form (compileBound ds U) (gatePlan ds U G T x y) <->
  ValidRequest ds U G (ConvertAt x y T).
Proof.
  unfold gatePlan. rewrite (@sanitize_exact _ _ _ (Nat.le_refl _)).
  split.
  - intro ok. pose proof (close_complete ok) as h.
    exact (compileTyped_sound (ex_intro _ _ (VIsDefEq_refl_l h))).
  - intro ok. exact (close_sound (ex_intro _ _
      (VIsDefEq_refl_l (compileTyped_complete ok)))).
Qed.

Theorem gate_exact ds U G T x y z A :
  VHasType E (compileBound ds U) [] (gate ds U G T x y z) A <->
  ValidRequest ds U G (ConvertAt x y T) /\
  VHasType E (compileBound ds U) [] z A.
Proof.
  unfold gate. rewrite (@guard_exact E _ [] _ _ _ _ wf inj I),
    <- (gatePlan_exact ds U G T x y). reflexivity.
Qed.

Theorem gate_typed ds U G T x y z :
  VExprWF E (compileBound ds U) [] (gate ds U G T x y z) <->
  ValidRequest ds U G (ConvertAt x y T) /\ VExprWF E (compileBound ds U) [] z.
Proof.
  split.
  - intros [A h]. destruct (proj1 (gate_exact ds U G T x y z A) h) as [ok hz].
    exact (conj ok (ex_intro _ A hz)).
  - intros [ok [A hz]]. exists A. exact (proj2 (gate_exact ds U G T x y z A) (conj ok hz)).
Qed.

Theorem gate_beta ds U G T x y z A :
  VIsDefEq E (compileBound ds U) [] (gate ds U G T x y z) z A <->
  ValidRequest ds U G (ConvertAt x y T) /\
  VHasType E (compileBound ds U) [] z A.
Proof.
  split.
  - intro h. exact (proj1 (gate_exact ds U G T x y z A) (VIsDefEq_refl_l h)).
  - intros [ok hz]. exact (guard_beta wf (proj2 (gatePlan_exact ds U G T x y) ok) hz).
Qed.

Theorem gate_step ds U G T x y z :
  headStep (gate ds U G T x y z) = Some z.
Proof.
  unfold gate, NestClassGuard.guard. cbn [headStep]. now rewrite vinst0_vlift.
Qed.

Corollary gate_run ds U G T x y z n :
  headRun (S n) (gate ds U G T x y z) = headRun n z.
Proof. cbn [headRun]. now rewrite gate_step. Qed.

Corollary gate_raw ds U G T x y z :
  VWHRed E (compileBound ds U) vpat_empty [] (gate ds U G T x y z) z.
Proof. exact (headStep_sound (gate_step ds U G T x y z)). Qed.

Theorem gate_clean ds U G T x y z :
  Clean (compileBound ds U) z ->
  Clean (compileBound ds U) (gate ds U G T x y z).
Proof.
  intros [cz [lz nz]].
  pose (P := gatePlan ds U G T x y).
  assert (cl : Clean (compileBound ds U) P) by apply sanitize_clean.
  destruct cl as [cp [lp np]].
  change (Clean (compileBound ds U)
    (VApp (VLam (VForallE P (vlift P)) (vlift z)) (VLam P (VBVar 0)))).
  unfold vlift. rewrite (@vclosedN_vliftN_eq P 1 0 cp), (@vclosedN_vliftN_eq z 1 0 cz).
  unfold Clean, vclosed. cbn [vclosedN vlevelWF vexpr_no_const].
  assert (wz : vclosedN 1 z) by exact (@vclosedN_mono z 0 1 (Nat.le_0_l _) cz).
  assert (wp : vclosedN 1 P) by exact (@vclosedN_mono P 0 1 (Nat.le_0_l _) cp).
  unfold vclosed in cp. repeat split; auto.
Qed.

Print Assumptions gate_exact.
Print Assumptions gate_typed.
Print Assumptions gate_beta.
Print Assumptions gate_step.
Print Assumptions gate_run.
Print Assumptions gate_raw.
Print Assumptions gate_clean.
