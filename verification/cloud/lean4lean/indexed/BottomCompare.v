(** Product comparison over trees with bottom leaves. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross.

Definition same a b := expr_eqb (paint a) (paint b).

Fixpoint bill a b :=
  match a,b with
  | leaf i,leaf j => 1
  | leaf _,arr _ _ => 5
  | arr x _,leaf _ => 4+right_depth (AtomView.shape x)
  | arr x y,arr u v =>
    if core_alpha_eq (paint a) (paint b) then 1
    else S (if same x u then Nat.max (bill x u) (bill y v) else bill x u)
  end.

Lemma agrees a b : same a b=true <-> classify bit a=classify bit b.
Proof.
  unfold same. revert b. induction a as [i|a ia b ib];intros [j|x y].
  - split;reflexivity.
  - destruct x;split;discriminate.
  - destruct a;split;discriminate.
  - cbn [paint expr_eqb classify]. rewrite Bool.andb_true_iff,ia,ib. intuition congruence.
Qed.

Lemma check_alpha a b : core_alpha_eq (paint a) (paint b)=true -> same a b=true.
Proof.
  unfold core_alpha_eq,same. destruct (core_alpha 256 _ _) as [[|] rem] eqn:e;
    [intro;now apply core_alpha_sound in e|discriminate].
Qed.

Section Ambient.
Variable e : environment.
Definition conv g f := defeq_method (checker f e []) g.

Lemma pi_step g n A B C D :
  core_alpha_eq (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) = false ->
  conv g (S n) (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) =
  (ok <- conv g n A C ;;
    if ok then conv (push_binding g A None) n B D else Accept false).
Proof.
  intro ne. unfold conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step, core_quick. rewrite ne.
  generalize (checker n e []). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g A C) as [[|]| |];try reflexivity.
  destruct (defeq_method rec (push_binding g A None) B D);reflexivity.
Qed.


Theorem compare a b f g :
  conv g f (paint a) (paint b) =
    if bill a b <=? f then Accept (same a b) else Decline OutOfFuel.
Proof.
  revert b f g. induction a as [i|x ix y iy];intros [j|u v] f g.
  - destruct f;reflexivity.
  - destruct f as [|n];[reflexivity|].
    assert (z : same (leaf i) (arr u v)=false) by (destruct u;reflexivity).
    rewrite z. cbn [bill paint]. unfold bottom.
    rewrite pi_step by (destruct u;reflexivity).
    unfold conv at 1. pose proof (@BottomCross.left e g u n) as cross.
    unfold BottomCross.conv in cross. rewrite cross. destruct n as [|[|[|[|n]]]];reflexivity.
  - destruct f as [|n];[reflexivity|].
    assert (z : same (arr x y) (leaf j)=false) by (destruct x;reflexivity).
    rewrite z. cbn [bill paint]. unfold bottom.
    rewrite pi_step by (destruct x;reflexivity).
    unfold conv at 1. pose proof (@BottomCross.right e g x n) as cross.
    unfold BottomCross.conv in cross. rewrite cross.
    change (4+right_depth (AtomView.shape x) <=? S n) with (3+right_depth (AtomView.shape x) <=? n).
    destruct (3+right_depth (AtomView.shape x) <=? n);reflexivity.
  - cbn [bill]. destruct (core_alpha_eq _ _) eqn:alpha.
    + rewrite (@check_alpha (arr x y) (arr u v) alpha). destruct f as [|n];[reflexivity|].
      apply CrossBase.defeq_alpha,alpha.
    + destruct f as [|n];[reflexivity|].
      change (same (arr x y) (arr u v)) with (same x u && same y v).
      change (paint (arr ?a ?b)) with (EPi NameAnon BDefault (paint a) (paint b)).
      rewrite pi_step by exact alpha. rewrite ix,iy.
      change (S ?k <=? S n) with (k <=? n).
      destruct (same x u), (Nat.leb_spec (bill x u) n),
        (Nat.leb_spec (bill y v) n), (Nat.leb_spec (Nat.max (bill x u) (bill y v)) n);
        try lia;reflexivity.
Qed.

End Ambient.

Print Assumptions agrees.
Print Assumptions check_alpha.
Print Assumptions compare.
