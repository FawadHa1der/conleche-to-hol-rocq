(** The first free slot of a guard denotes L, all others denote R.
    Scoping at two gives exactly one slot per label. Locally bound
    variables stay bound. Leaf assignments may use ambient assumptions. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine TwinStep TwinCore
  BodyChecks Arrows WeakHead LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition slot d i := if i <? d then EBVar i else TwinStep.ctor (i =? d) one.
Fixpoint paint d (p:nat -> expr) (t:tm tree) :=
  match t with
  | var i => slot d i
  | lam a b => ELam NameAnon BDefault (etch p a) (paint (S d) (raise p) b)
  | app f x => EApp (paint d p f) (paint d p x)
  end.
Definition test p := paint 0 p.

Lemma paint_read ps t : forall d k p q, reads ps k p q -> d <= k ->
  exists X, read ps k (paint d p t) = Some X.
Proof.
  induction t; intros d k p q rd le; cbn [paint].
  - unfold slot. destruct (Nat.ltb_spec i d).
    + cbn [read]. rewrite (proj2 (Nat.ltb_lt i k) ltac:(lia)). eexists;reflexivity.
    + destruct (i =? d);eexists;reflexivity.
  - destruct (IHt (S d) (S k) _ _ (raise_reads rd) ltac:(lia)) as [B rb].
    cbn [read]. rewrite (etch_read a rd),rb. eexists;reflexivity.
  - destruct (IHt1 d k _ _ rd le) as [F rf],(IHt2 d k _ _ rd le) as [X rx].
    cbn [read]. rewrite rf,rx. eexists;reflexivity.
Qed.

Lemma paint_lift t : forall d k p q, k <= d ->
  (forall i, q i = Syntax.lift 1 k (p i)) ->
  paint (S d) q (Arrows.lift k t) = Syntax.lift 1 k (paint d p t).
Proof.
  induction t; intros d k p q le h; cbn [Arrows.lift paint Syntax.lift].
  - unfold slot. destruct (Nat.leb_spec k i), (Nat.ltb_spec i d);
      cbn [Syntax.lift]; repeat match goal with
      | |- context [ ?i <? ?j ] => destruct (Nat.ltb_spec i j)
      | |- context [ ?i <=? ?j ] => destruct (Nat.leb_spec i j)
      | |- context [ ?i =? ?j ] => destruct (Nat.eqb_spec i j)
      end; try lia;reflexivity.
  - rewrite (lift_etch a h). f_equal. apply IHt;[lia|].
    intro i. unfold raise. rewrite h, commute by lia. reflexivity.
  - now rewrite (IHt1 d k p q le h), (IHt2 d k p q le h).
Qed.

Lemma paint_sub t : forall d p q x y,
  (forall i, q i = subst d y (p i)) -> paint d q x = Syntax.lift d 0 y ->
  paint d q (Arrows.sub d x t) = subst d y (paint (S d) p t).
Proof.
  induction t; intros d p q x y h e; cbn [paint Arrows.sub subst].
  - unfold slot. destruct (Nat.eqb_spec i d).
    + subst i. rewrite (proj2 (Nat.ltb_lt d (S d)) ltac:(lia)).
      cbn [subst]. rewrite Nat.eqb_refl,e. destruct d;[apply lift_zero|reflexivity].
    + cbn [paint]. unfold slot. destruct (Nat.ltb_spec i (S d)); cbn [subst];
        repeat match goal with
        | |- context [ ?i <? ?j ] => destruct (Nat.ltb_spec i j)
        | |- context [ ?i =? ?j ] => destruct (Nat.eqb_spec i j)
        end;try lia;reflexivity.
  - rewrite (subst_etch a h). f_equal. apply IHt.
    + intro i. unfold raise. rewrite h,subst_raise by lia. reflexivity.
    + rewrite (paint_lift x (d:=d) (k:=0) (p:=q) (q:=raise q) (Nat.le_0_l d) (fun _ => eq_refl)).
      rewrite e,lift_add by lia. reflexivity.
  - now rewrite (IHt1 d p q x y h e), (IHt2 d p q x y h e).
Qed.

Lemma paint_beta p b x :
  test p (Arrows.sub 0 x b) = instantiate (paint 1 (raise p) b) (test p x).
Proof.
  apply paint_sub.
  - intro i. unfold raise. rewrite (drop_lift (p i) 0 0). symmetry. apply lift_zero.
  - now rewrite lift_zero.
Qed.

Lemma test_step p t u : labelled_wh t u -> raw (test p t) (test p u).
Proof.
  induction 1; cbn [test paint slot]; [rewrite paint_beta; constructor|now constructor].
Qed.

Lemma test_reflect p x y : raw x y ->
  forall t, x = test p t -> exists u, labelled_wh t u /\ y = test p u.
Proof.
  induction 1; intros [i|a c|l z] e; cbn [test paint slot] in e; try discriminate.
  - destruct l; try discriminate. cbn [test paint slot] in e. injection e; intros; subst.
    eexists. split; [apply labelled_head|symmetry;apply paint_beta].
  - injection e; intros; subst. destruct (IHraw l eq_refl) as [j [h ->]].
    exists (app j z). split; [now apply labelled_spine|reflexivity].
Qed.

Lemma test_image p t y : VRTClosure raw (test p t) y <->
  exists u, VRTClosure labelled_wh t u /\ y = test p u.
Proof.
  split.
  - induction 1 as [|x z _ [v [r ->]] h].
    + exists t. split; [constructor|reflexivity].
    + destruct (test_reflect (p:=p) h (t:=v) eq_refl) as [u [s eq]].
      exists u. split; [exact (VRTC_tail r s)|exact eq].
  - intros [u [r ->]]. induction r as [|v w _ ih h]; [constructor|].
    exact (VRTC_tail ih (test_step p h)).
Qed.

Lemma test_normal p t :
  (forall y, ~ raw (test p t) y) <-> (forall u, ~ wh_step (forget t) u).
Proof.
  split; intros norm y h.
  - destruct (forget_reflect h (t:=t) eq_refl) as [u [s _]]. exact (norm _ (test_step p s)).
  - destruct (test_reflect (p:=p) h (t:=t) eq_refl) as [u [s _]]. exact (norm _ (forget_wh s)).
Qed.

Print Assumptions paint_read.
Print Assumptions paint_lift.
Print Assumptions paint_sub.
Print Assumptions paint_beta.
Print Assumptions test_step.
Print Assumptions test_reflect.
Print Assumptions test_image.
Print Assumptions test_normal.
