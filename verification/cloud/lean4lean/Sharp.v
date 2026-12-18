(** A tight family for both the height and the number of values needed
    in a separating valuation. The variable masked by z can contribute
    a new maximum through y only when z vanishes and y is positive. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel Universes.
From ConLeche Require Import Syntax.
From Joint Require Import UniverseBridge GuardInvariant.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint raised_y (d : nat) : VLevel :=
  match d with
  | 0 => VLParam 1
  | S k => VLSucc (raised_y k)
  end.

Definition masked (d : nat) : VLevel :=
  VLMax (raised_y d) (VLIMax (VLParam 0) (VLParam 2)).
Definition exposed (d : nat) : VLevel :=
  VLMax (masked d) (VLIMax (VLParam 0) (VLParam 1)).

Theorem sharp_family_size d :
  succ_depth (lean (exposed d)) = d /\ succ_depth (lean (masked d)) = d /\
  vlevel_wf 3 (exposed d) /\ vlevel_wf 3 (masked d).
Proof.
  assert (A : succ_depth (lean (raised_y d)) = d).
  { induction d; [reflexivity|]. cbn [raised_y lean succ_depth]. now rewrite IHd. }
  assert (B : vlevel_wf 3 (raised_y d)).
  { clear A. induction d; [cbn; lia|exact IHd]. }
  unfold exposed, masked. cbn [vlevel_wf lean succ_depth].
  rewrite A. repeat split; first [exact B|lia].
Qed.

Definition separates_at (d x y z : nat) : Prop :=
  z = 0 /\ 0 < y /\ d + y < x.

Local Lemma separated_max d x y z :
  Nat.max (Nat.max (d + y) (vlevel_imax_nat x z)) (vlevel_imax_nat x y) <>
  Nat.max (d + y) (vlevel_imax_nat x z) <-> separates_at d x y z.
Proof.
  unfold separates_at. destruct y, z; cbn [vlevel_imax_nat]; lia.
Qed.

Local Lemma raised_lean rho d :
  level_eval rho (lean (raised_y d)) = d + rho (lkey 1).
Proof.
  induction d; [reflexivity|]. cbn [raised_y lean level_eval]. now rewrite IHd.
Qed.

Local Lemma raised_con rho d :
  Level_eval rho (con (raised_y d)) = d + rho (key 1).
Proof.
  induction d; [reflexivity|]. cbn [raised_y con Level_eval]. now rewrite IHd.
Qed.

Theorem sharp_lean d rho :
  level_eval rho (lean (exposed d)) <> level_eval rho (lean (masked d)) <->
  separates_at d (rho (lkey 0)) (rho (lkey 1)) (rho (lkey 2)).
Proof.
  unfold exposed, masked. cbn [lean level_eval]. rewrite raised_lean.
  apply separated_max.
Qed.

Theorem sharp_con d rho :
  Level_eval rho (con (exposed d)) <> Level_eval rho (con (masked d)) <->
  separates_at d (rho (key 0)) (rho (key 1)) (rho (key 2)).
Proof.
  unfold exposed, masked. cbn [con Level_eval]. rewrite raised_con.
  pose proof (separated_max d (rho (key 0)) (rho (key 1)) (rho (key 2))) as H.
  unfold SetTheory.imaxNat, vlevel_imax_nat in *.
  destruct (rho (key 1)), (rho (key 2)); exact H.
Qed.

(** No choice of two naturals suffices, even if arbitrarily far apart. *)
Theorem two_values_fail d a b x y z :
  (x = a \/ x = b) -> (y = a \/ y = b) -> (z = a \/ z = b) ->
  ~ separates_at d x y z.
Proof. unfold separates_at. lia. Qed.

Theorem small_values_fail d x y z :
  x <= d + 1 -> ~ separates_at d x y z.
Proof. unfold separates_at. lia. Qed.

(** Even allowing every natural in the optimal interval forces a
    unique assignment to the three parameters. *)
Theorem unique_optimal_values d x y z :
  x <= d + 2 ->
  (separates_at d x y z <-> x = d + 2 /\ y = 1 /\ z = 0).
Proof. unfold separates_at. lia. Qed.

Theorem sharp_witness d :
  let xs := (d + 2) :: 1 :: 0 :: nil in
  level_eval (lenv xs) (lean (exposed d)) <> level_eval (lenv xs) (lean (masked d)) /\
  Level_eval (env xs) (con (exposed d)) <> Level_eval (env xs) (con (masked d)).
Proof.
  cbv zeta. rewrite sharp_lean, sharp_con.
  change (separates_at d (d + 2) 1 0 /\ separates_at d (d + 2) 1 0).
  unfold separates_at. lia.
Qed.

Print Assumptions sharp_family_size.
Print Assumptions sharp_lean.
Print Assumptions sharp_con.
Print Assumptions two_values_fail.
Print Assumptions small_values_fail.
Print Assumptions unique_optimal_values.
Print Assumptions sharp_witness.
