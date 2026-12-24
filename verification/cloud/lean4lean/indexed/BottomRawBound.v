(** At bottom leaves the right spine ends with imax 1 0. The raw
    comparison bound is at most one more than the generic mixed
    case, compared with two extra units at atomic fibre leaves. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.
From Joint Require Import BottomRaw.

Definition self a := BottomCompare.bill a a.
Definition spine a := ShapeBase.right_depth (AtomView.shape a).

Fixpoint weight (a:Arrows.tree) :=
  match a with leaf _ => 3 | arr x y => S (weight x+weight y) end.

Lemma size a n :
  core_alpha n (paint a) (paint a) = (weight a <=? n, n-weight a).
Proof.
  revert n. induction a as [i|a ia b ib];intro n.
  - destruct n as [|[|[|n]]];try reflexivity. cbn [weight Nat.sub]. now rewrite Nat.sub_0_r.
  - destruct n as [|n];[reflexivity|].
    cbn [paint core_alpha]. rewrite ia.
    destruct (Nat.leb_spec (weight a) n).
    + rewrite ib. cbn [weight Nat.sub Nat.leb].
      destruct (Nat.leb_spec (weight b) (n-weight a)),
        (Nat.leb_spec (weight a+weight b) n);try lia;f_equal;lia.
    + cbn [weight Nat.sub Nat.leb]. destruct (Nat.leb_spec (weight a+weight b) n);
        try lia. f_equal;lia.
Qed.

Lemma compressed a : weight a<=256 -> self a=1.
Proof.
  intro small. unfold self. destruct a as [i|x y];[reflexivity|].
  cbn [BottomCompare.bill]. unfold core_alpha_eq.
  now rewrite size,(proj2 (Nat.leb_le _ _) small).
Qed.

Lemma missed x y : 256 < weight (arr x y) ->
  self (arr x y) = S (Nat.max (self x) (self y)).
Proof.
  intro big. unfold self. cbn [BottomCompare.bill]. unfold core_alpha_eq.
  now rewrite size,(proj2 (Nat.leb_gt _ _) big),
    (proj2 (BottomCompare.agrees x x) eq_refl).
Qed.

Lemma children x y :
  S (Nat.max (self x) (self y)) <= Nat.max 2 (self (arr x y)).
Proof.
  destruct (le_dec (weight (arr x y)) 256) as [small|big].
  - change (S (weight x+weight y)<=256) in small.
    rewrite (@compressed x ltac:(lia)),(@compressed y ltac:(lia)). lia.
  - rewrite (@missed x y ltac:(lia)). lia.
Qed.

Definition cap a := S (Nat.max (2+spine a) (self a)).

Lemma spread a : S (fallback a) <= cap a /\ cap a <= S (S (fallback a)).
Proof. unfold fallback,cap,self,spine. lia. Qed.

Theorem bounded t u a : price t u a<=cap a.
Proof.
  revert u a. induction t as [i|x t ih|f jf v jv];intros [j|z u|g w] a;
    cbn [price];destruct (core_alpha_eq _ _);try (unfold cap;lia);try apply (proj1 (spread _)).
  destruct a as [k|a b];[apply (proj1 (spread _))|].
  specialize (ih u b). pose proof (children a b) as branch.
  change (S (Nat.max (self a) (price t u b))<=cap (arr a b)).
  unfold cap,spine in *. cbn [AtomView.shape ShapeBase.right_depth]. lia.
Qed.

Print Assumptions size.
Print Assumptions compressed.
Print Assumptions missed.
Print Assumptions children.
Print Assumptions spread.
Print Assumptions bounded.
