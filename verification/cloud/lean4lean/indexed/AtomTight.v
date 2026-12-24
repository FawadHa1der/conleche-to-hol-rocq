(** Two different slots in the surrounding context, seen through d binders.
    The alpha test fails at every level, even beyond the test's budget.
    Any labelling works, in particular the constant false labelling. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import ShapeBase Arrows AtomView AtomCost AtomAdmit.
From Joint Require AtomProof AtomCompare AtomPrice.
Import ListNotations.

Definition atom := Arrows.leaf 0.
Definition gamma := [atom;atom].
Fixpoint tower (d:nat) : Arrows.tree :=
  match d with 0 => atom | S n => arr atom (tower n) end.
Fixpoint slot (d i:nat) : tm Arrows.tree :=
  match d with 0 => var i | S n => Arrows.lam atom (slot n (S i)) end.
Definition work (d:nat) := match d with 0 => 0 | S _ => 1 end.

Theorem height d : depth (shape (tower d)) = d.
Proof. induction d;[reflexivity|]. change (S (depth (shape (tower d))) = S d). now f_equal. Qed.

Section Labels.
Variable bit : nat -> bool.

Lemma cost d G i : nth_error G i = Some atom ->
  analyze bit G (slot d i) = (work d, returns (tower d)).
Proof.
  revert G i. induction d as [|d ih];intros G i hit;cbn [slot analyze].
  - now rewrite hit.
  - rewrite (ih (atom::G) (S i) hit). destruct d;reflexivity.
Qed.

Theorem first d : analyze bit gamma (slot d 0) = (work d, returns (tower d)).
Proof. apply cost. reflexivity. Qed.

Theorem second d : analyze bit gamma (slot d 1) = (work d, returns (tower d)).
Proof. apply cost. reflexivity. Qed.

Lemma distinct d i j : i<>j ->
  expr_eqb (body bit (slot d i)) (body bit (slot d j)) = false.
Proof.
  revert i j. induction d as [|d ih];intros i j ne.
  - change ((i =? j) = false). now apply Nat.eqb_neq.
  - cbn [slot]. rewrite !AtomProof.lambda. cbn [expr_eqb].
    rewrite (ih (S i) (S j) ltac:(congruence)). apply andb_false_r.
Qed.

Lemma miss d i j : i<>j ->
  core_alpha_eq (body bit (slot d i)) (body bit (slot d j)) = false.
Proof.
  intro ne. unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:e;
    [|reflexivity].
  apply core_alpha_sound in e. rewrite (distinct d i j ne) in e. discriminate.
Qed.

Lemma unit_bill : AtomCompare.bill bit atom atom = 1.
Proof. unfold atom. cbn [AtomCompare.bill]. destruct (bit 0);reflexivity. Qed.

Theorem slot_price d i j : i<>j ->
  AtomPrice.price bit (slot d i) (slot d j) (tower d) = d+3.
Proof.
  revert i j. induction d as [|d ih];intros i j ne.
  - cbn [slot tower AtomPrice.price].
    pose proof (miss 0 i j ne) as e. cbn [slot] in e. rewrite e.
    change (S (Nat.max 2 (Nat.max 0 (AtomCompare.bill bit atom atom))) = 3).
    now rewrite unit_bill.
  - cbn [slot tower AtomPrice.price].
    pose proof (miss (S d) i j ne) as e. cbn [slot] in e.
    rewrite e,unit_bill,(ih (S i) (S j) ltac:(congruence)).
    rewrite Nat.max_r by lia. reflexivity.
Qed.

Theorem exact_price d : AtomPrice.price bit (slot d 0) (slot d 1) (tower d) = d+3.
Proof. apply slot_price. discriminate. Qed.

End Labels.

Print Assumptions height.
Print Assumptions first.
Print Assumptions second.
Print Assumptions miss.
Print Assumptions slot_price.
Print Assumptions exact_price.
