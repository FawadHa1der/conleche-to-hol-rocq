(** On a single support, every increasing coordinate keeps
    increasing. A maximum can change its winning branch but cannot
    lose an increase already observed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition triple (a b c:nat) :=
  a<=b /\ b<=c /\ (a=0 -> c=0) /\ (a<b -> b<c).

Lemma propagate u p x y :
  (forall i, triple (nth i p 0) (nth i x 0) (nth i y 0)) ->
  triple (val p u) (val x u) (val y u).
Proof.
  intro everywhere. induction u as [|u ih|u ih v jh|u ih v jh|i].
  - unfold triple. cbn [vlevel_eval]. lia.
  - unfold triple in *. cbn [vlevel_eval]. lia.
  - unfold triple in *. cbn [vlevel_eval]. lia.
  - unfold triple in *. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val p v),(val x v),(val y v);lia.
  - apply everywhere.
Qed.

Theorem strict u p x y :
  (forall i, nth i p 0<=nth i x 0 /\ nth i x 0<=nth i y 0 /\
    (nth i p 0=0 -> nth i y 0=0) /\ (nth i p 0<nth i x 0 -> nth i x 0<nth i y 0)) ->
  val p u<val x u -> val x u<val y u.
Proof. intro h. exact (proj2 (proj2 (proj2 (@propagate u p x y h)))). Qed.

Definition increment (a b:nat) := a<=b /\ b<=S a /\ (a=0 -> b=0).

Lemma unit_step u x y :
  (forall i, increment (nth i x 0) (nth i y 0)) ->
  increment (val x u) (val y u).
Proof.
  intro everywhere. induction u as [|u ih|u ih v jh|u ih v jh|i].
  - unfold increment. cbn [vlevel_eval]. lia.
  - unfold increment in *. cbn [vlevel_eval]. lia.
  - unfold increment in *. cbn [vlevel_eval]. lia.
  - unfold increment in *. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val x v),(val y v);lia.
  - apply everywhere.
Qed.

Theorem step u x y :
  (forall i, nth i x 0<=nth i y 0 /\ nth i y 0<=S (nth i x 0) /\
    (nth i x 0=0 -> nth i y 0=0)) ->
  val y u<=S (val x u).
Proof. intro h. exact (proj1 (proj2 (@unit_step u x y h))). Qed.

Theorem tight u p x y :
  (forall i, triple (nth i p 0) (nth i x 0) (nth i y 0)) ->
  (forall i, increment (nth i x 0) (nth i y 0)) ->
  val p u<val x u -> val y u=S (val x u).
Proof.
  intros grows small rise. pose proof (@strict u p x y grows rise).
  pose proof (@step u x y small). lia.
Qed.

Print Assumptions propagate.
Print Assumptions strict.
Print Assumptions unit_step.
Print Assumptions step.
Print Assumptions tight.
