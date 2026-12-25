(** Allow every natural numeral. If the operator no longer reaches
    the named call, count the exact batches it spends delivering an
    arbitrary continuation. Repetition then charges every copy. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows BottomView.
From Weave Require Prefix Iter.
From Weave Require Import Witness.
From Chord Require Triple NumeralStep Action Growth.
From Grove Require Import Forest Measure Logical.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive stage := silent (h:nat) | active (h:nat).
Definition bump s:=match s with silent h=>silent (S h) | active h=>active (S h) end.
Definition scale r s:=match r,s with
  | 0,_=>silent 1
  | S _,silent h=>silent (S (r*h))
  | S _,active h=>active (S h)
  end.
Definition cost:=@height stage bump scale (active 0).

Definition passes t h:=forall y k z,Prefix.trace k (body y) z ->
  Prefix.trace (h+k) (body (Arrows.app t y)) z.
Definition represents t s w:=match s with
  | silent h=>w=0 /\ passes t h
  | active h=>Action.acts t h w
  end.

Lemma transfer t u s w : before t u -> represents u s w -> represents t (bump s) w.
Proof.
  destruct s as [h|h];cbn [represents bump];intros pre ok.
  - destruct ok as [eq tr]. split;[exact eq|].
    intros y k z tail. exact (@pre (h+k) [body y] z (tr _ _ _ tail)).
  - apply (@Action.wrap t u h w);[|exact ok].
    intros y z. exact (pre h [body y] z).
Qed.

Lemma multiple u h : passes u h -> forall n y k z,Prefix.trace k (body y) z ->
  Prefix.trace (n*h+k) (body (Triple.iter n u y)) z.
Proof.
  intros step n y k z tr. induction n as [|n ih];[assumption|].
  replace (S n*h+k) with (h+(n*h+k)) by lia. exact (step _ _ _ ih).
Qed.

Lemma ground a r : 0<=r -> @realizes stage represents 1 (Triple.num a r) (scale r) r.
Proof.
  intros _ u s w input. destruct r as [|r].
  - destruct s;split;[reflexivity| |reflexivity|];intros y k z tail;
      exact (@NumeralStep.zero a 0 k u y z tail).
  - destruct s as [h|h].
    + destruct input as [eq early]. split.
      * change (S r*w=0). now rewrite eq,Nat.mul_0_r.
      * intros y k z tail. exact (@NumeralStep.zero a (S r) _ u y z
          (@multiple u h early (S r) y k z tail)).
    + exact (@Growth.numeral a (S r) (Nat.le_add_r 1 r) u h w input).
Qed.

Lemma any q : good 0 q.
Proof. induction q;cbn [good];[lia|auto]. Qed.
Lemma all x : valid 0 x.
Proof. induction x;cbn [valid];[exact I|now split;[apply any|]]. Qed.

Theorem exact x : represents (term x) (cost x) (uses x).
Proof.
  rewrite <-original. exact (@input_ok stage bump scale represents 0 transfer ground x
    (var 0) (active 0) (all x) Action.variable).
Qed.

Theorem cases x :
  match cost x with
  | silent h=>uses x=0 /\ Prefix.trace h (body (top x)) (body id)
  | active h=>Action.acts (term x) h (uses x)
  end.
Proof.
  pose proof (exact x) as ok. destruct (cost x) as [h|h];[|exact ok].
  destruct ok as [eq tr]. split;[assumption|]. unfold top.
  pose proof (tr id 0 _ Iter.identity) as yes. now rewrite Nat.add_0_r in yes.
Qed.

Print Assumptions transfer.
Print Assumptions multiple.
Print Assumptions ground.
Print Assumptions any.
Print Assumptions all.
Print Assumptions exact.
Print Assumptions cases.
