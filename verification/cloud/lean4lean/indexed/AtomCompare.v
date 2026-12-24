(** Mixed fibre colours. Charge only the left subtree on domain
    disagreement, and one step on a successful bounded alpha test. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.

Section Labels.
Variable bit : nat -> bool.
Definition same a b := expr_eqb (paint bit a) (paint bit b).

Fixpoint bill a b :=
  match a,b with
  | leaf i,leaf j => if Bool.eqb (bit i) (bit j) then 1 else 7
  | leaf _,arr _ _ => 3
  | arr _ y,leaf _ => 3+right_depth (shape y)
  | arr x y,arr u v =>
    if core_alpha_eq (paint bit a) (paint bit b) then 1
    else S (if same x u then Nat.max (bill x u) (bill y v) else bill x u)
  end.

Lemma agrees a b : same a b=true <-> classify bit a=classify bit b.
Proof. apply AtomView.eqb. Qed.

Lemma check_alpha a b : core_alpha_eq (paint bit a) (paint bit b)=true -> same a b=true.
Proof.
  unfold core_alpha_eq,same. destruct (core_alpha 256 _ _) as [[|] rem] eqn:e;
    [intro;now apply core_alpha_sound in e|discriminate].
Qed.

Theorem compare a b f g :
  MotiveUnder.conv g f (paint bit a) (paint bit b) =
    if bill a b <=? f then Accept (same a b) else Decline OutOfFuel.
Proof.
  revert b f g. induction a as [i|x ix y iy];intros [j|u v] f g.
  - cbn [bill]. change (paint bit (leaf ?z)) with (tag_type (bit z)).
    rewrite AtomMiss.opposite. unfold same. cbn [paint].
    destruct (bit i),(bit j);reflexivity.
  - exact (@AtomMiss.leaf_left bit g u v (bit i) f).
  - exact (@AtomMiss.leaf_right bit g x y (bit j) f).
  - cbn [bill]. destruct (core_alpha_eq _ _) eqn:e.
    + rewrite (@check_alpha (arr x y) (arr u v) e). destruct f as [|n];[reflexivity|].
      apply CrossBase.defeq_alpha,e.
    + destruct f as [|n];[reflexivity|].
      change (same (arr x y) (arr u v)) with (same x u && same y v).
      change (paint bit (arr ?a ?b)) with (EPi NameAnon BDefault (paint bit a) (paint bit b)).
      rewrite ShapeCompare.pi_step by exact e. rewrite ix,iy.
      change (S ?k <=? S n) with (k <=? n).
      destruct (same x u), (Nat.leb_spec (bill x u) n),
        (Nat.leb_spec (bill y v) n), (Nat.leb_spec (Nat.max (bill x u) (bill y v)) n);
        try lia;reflexivity.
Qed.

End Labels.

Print Assumptions agrees.
Print Assumptions check_alpha.
Print Assumptions compare.
