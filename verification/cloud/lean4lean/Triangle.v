(** Operational success need not define an equivalence relation. *)
From Stdlib Require Import ZArith.
From LeanPort Require Import SemanticModel.
From LeanPort Require Syntax.
From ConLeche Require Import Syntax LevelCompare.
From Joint Require Import UniverseBridge.
Import UniverseCompare.
Unset Implicit Arguments.

Definition mid_level := VLSucc (VLIMax (VLParam 0) (VLParam 0)).

Theorem triangle :
  con_check left_level mid_level = Some true /\
  con_check mid_level right_level = Some true /\
  con_check left_level right_level = Some false.
Proof. repeat split; reflexivity. Qed.

Theorem no_exact_keys (K : Type) (canon : VLevel -> K) :
  ~ (forall u v, con_check u v = Some true <-> canon u = canon v).
Proof.
  intros complete. destruct triangle as [ab [bc ac]].
  assert (bad : con_check left_level right_level = Some true).
  { apply complete. transitivity (canon mid_level); apply complete; assumption. }
  congruence.
Qed.

Theorem splitting_first :
  byCases (leqCore defaultFuel) (key 0) (con left_level) (con right_level) 0%Z = Some true /\
  byCases (leqCore defaultFuel) (key 0) (con right_level) (con left_level) 0%Z = Some true.
Proof. split; reflexivity. Qed.

Print Assumptions triangle.
Print Assumptions no_exact_keys.
Print Assumptions splitting_first.
