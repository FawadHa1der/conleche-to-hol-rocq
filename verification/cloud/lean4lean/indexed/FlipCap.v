(** Raw comparison is bounded by the right spine and the reflexive
    type comparison. Long left branches only enter via type comparison. *)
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
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight AtomDecision.
From Joint Require Import FlipCost.
From Joint Require FlipPublic ShapeAlphaBase.

Section Labels.
Variable bit : nat -> bool.

Definition weight a := ShapeAlphaBase.nodes (shape a).
Definition self a := AtomCompare.bill bit a a.

Lemma size a n :
  core_alpha n (paint bit a) (paint bit a) = (weight a <=? n, n-weight a).
Proof.
  unfold weight. revert n. induction a as [i|a ia b ib];intro n.
  - exact (ShapeAlphaBase.size ShapeBase.leaf (bit i) n).
  - destruct n as [|n];[reflexivity|].
    cbn [paint core_alpha]. rewrite ia.
    destruct (Nat.leb_spec (ShapeAlphaBase.nodes (shape a)) n).
    + rewrite ib. cbn [shape ShapeAlphaBase.nodes Nat.sub Nat.leb].
      destruct (Nat.leb_spec (ShapeAlphaBase.nodes (shape b)) (n-ShapeAlphaBase.nodes (shape a))),
        (Nat.leb_spec (ShapeAlphaBase.nodes (shape a)+ShapeAlphaBase.nodes (shape b)) n);
        try lia;f_equal;lia.
    + cbn [shape ShapeAlphaBase.nodes Nat.sub Nat.leb].
      destruct (Nat.leb_spec (ShapeAlphaBase.nodes (shape a)+ShapeAlphaBase.nodes (shape b)) n);
        try lia. f_equal;lia.
Qed.

Lemma compressed a : weight a <= 256 -> self a=1.
Proof.
  intro le. unfold self. destruct a as [i|x y];cbn [AtomCompare.bill].
  - now rewrite Bool.eqb_reflx.
  - unfold core_alpha_eq. rewrite size,(proj2 (Nat.leb_le _ _) le). reflexivity.
Qed.

Lemma children x y :
  S (Nat.max (self x) (self y)) <= Nat.max 2 (self (arr x y)).
Proof.
  unfold self at 3. cbn [AtomCompare.bill]. unfold core_alpha_eq.
  rewrite size. destruct (Nat.leb_spec (weight (arr x y)) 256) as [H|H].
  - change (S (weight x+weight y) <= 256) in H.
    now rewrite (@compressed x ltac:(lia)),(@compressed y ltac:(lia)).
  - cbn [fst]. rewrite (proj2 (AtomCompare.agrees bit x x) eq_refl).
    apply Nat.le_max_r.
Qed.

Definition cap a := S (Nat.max (2+right_depth (shape a)) (self a)).

Lemma floor_cap a : S (fallback bit a) <= cap a /\ cap a <= S (fallback bit a)+2.
Proof. unfold fallback,cap,self. lia. Qed.

Theorem bounded t u a : price bit t u a <= cap a.
Proof.
  revert u a. induction t as [i|x t ih|f jf v jv];intros [j|z u|g w] a;
    cbn [price];destruct (core_alpha_eq _ _);try (unfold cap;lia);try apply (proj1 (floor_cap _)).
  destruct a as [k|a b];[apply (proj1 (floor_cap _))|].
  specialize (ih u b). pose proof (children a b) as branch.
  change (S (Nat.max (self a) (price bit t u b))<=cap (arr a b)).
  unfold cap in *. cbn [shape right_depth]. lia.
Qed.

End Labels.

Print Assumptions size.
Print Assumptions compressed.
Print Assumptions children.
Print Assumptions floor_cap.
Print Assumptions bounded.
