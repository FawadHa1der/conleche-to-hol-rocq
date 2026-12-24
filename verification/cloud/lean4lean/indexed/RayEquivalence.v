(** An executable comparison on a suite independent of the expressions.
    The optimality theorem concerns fixed evaluation points. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel RayLabels RayOptimal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition compare U d u v :=
  forallb (fun xs => vlevel_eval xs u =? vlevel_eval xs v) (suite U d).

Theorem correct U d u v :
  vlevel_wf U u -> vlevel_wf U v -> depth u <= d -> depth v <= d ->
  (compare U d u v = true <-> vlevel_equiv u v).
Proof.
  intros wu wv du dv. unfold compare. rewrite forallb_forall. split.
  - intros ok. apply (enough wu wv du dv). intros ys m. apply Nat.eqb_eq,ok,m.
  - intros eq xs _. apply Nat.eqb_eq,eq.
Qed.

Definition x := VLParam 0.
Definition y := VLParam 1.
Definition one := VLSucc VLZero.
Definition two := VLSucc one.

Example tests :
  length (suite 2 2) = 8 /\ length (suite 4 2) = 48 /\
  compare 2 2 (VLIMax x y) (VLIMax (VLMax x y) y) = true /\
  compare 2 2 (VLIMax x y) (VLMax x y) = false /\
  compare 2 2 (VLSucc (VLSucc y)) (VLMax (VLSucc (VLSucc y)) (VLIMax x y)) = false /\
  compare 2 2 (VLMax (VLMax x y) one) (VLMax (VLMax x y) two) = false.
Proof. repeat split;reflexivity. Qed.

Print Assumptions correct.
Print Assumptions tests.
