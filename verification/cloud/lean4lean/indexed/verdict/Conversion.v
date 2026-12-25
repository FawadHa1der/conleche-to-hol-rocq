(** Public conversion on painted proposition types. All raw environments
    and local contexts give the same result. At rank one every pair is
    declaratively equal, although the executable test still compares shapes. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows BottomWorld BottomView Spectrum Pullback.
From Joint Require BottomCheck BottomCompare DLeafSimple.
From Canopy Require Cases Fixed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition raw env g f a b := defeq f env [] g (paint a) (paint b).

Theorem declarative F high U G a b :
  Cases.regime F high -> VCtxWF F U G ->
  (VIsDefEqU F U G (A a) (A b) <-> high=true \/ BottomCompare.same a b=true).
Proof.
  intros [wf ok] wg. destruct high.
  - split;[auto|]. intros _. exists (VSort VLZero).
    exact (@numeric_erasure F 1 U wf ok G (VSort VLZero) _ _ wg
      (VHasType_sort F U G VLZero I) (formed wf U G a) (formed wf U G b)).
  - rewrite BottomCompare.agrees. split.
    + intros [T eq]. destruct ok as (E&we&inj&pull).
      destruct (pull _ _ _ _ _ wg eq) as (f&K&cm&wk&h).
      rewrite !(Fixed.tree_fixed cm) in h. right.
      exact (proj1 (@rigid E we inj U _ a b wk) (ex_intro _ _ h)).
    + intros [bad|same];[discriminate|].
      apply (proj1 (BottomWorld.same a b)) in same. rewrite same.
      exact (ex_intro _ _ (formed wf U G b)).
Qed.

Lemma answer env g f a b val :
  raw env g f a b=Accept val <->
  BottomCompare.bill a b<=f /\ BottomCompare.same a b=val.
Proof.
  unfold raw. rewrite BottomCheck.conversion.
  destruct (Nat.leb_spec (BottomCompare.bill a b) f).
  - split;[injection 1 as ->;auto|intros [_ ->];reflexivity].
  - split;[discriminate|intros [bad _];lia].
Qed.

Theorem low env g f F U G a b : Cases.regime F false -> VCtxWF F U G ->
  (raw env g f a b=Accept true <->
    BottomCompare.bill a b<=f /\ VIsDefEqU F U G (A a) (A b)).
Proof.
  intros h wg. rewrite answer,(declarative a b h wg). intuition discriminate.
Qed.

Theorem discrepancy env g F high U G a b : Cases.regime F high -> VCtxWF F U G ->
  (VIsDefEqU F U G (A a) (A b) /\ (forall f,raw env g f a b<>Accept true) <->
    high=true /\ BottomCompare.same a b=false).
Proof.
  intros h wg. rewrite (declarative a b h wg).
  assert (never:(forall f,raw env g f a b<>Accept true) <-> BottomCompare.same a b=false).
  { split.
    - intro no. specialize (no (BottomCompare.bill a b)).
      rewrite answer in no. destruct (BottomCompare.same a b);auto.
      exfalso. apply no. auto.
    - intros ne f yes. apply answer in yes. destruct yes;congruence. }
  rewrite never. intuition congruence.
Qed.

Theorem rejection env g f F high U G a b : Cases.regime F high -> VCtxWF F U G ->
  (VIsDefEqU F U G (A a) (A b) /\ raw env g f a b=Accept false <->
   high=true /\ BottomCompare.same a b=false /\ BottomCompare.bill a b<=f).
Proof.
  intros h wg. rewrite answer,(declarative a b h wg). intuition congruence.
Qed.

Theorem contrast env g F high U G i a b : Cases.regime F high -> VCtxWF F U G ->
  (VIsDefEqU F U G (A (leaf i)) (A (arr a b)) <-> high=true) /\
  (forall f,raw env g f (leaf i) (arr a b)=
    if 5<=?f then Accept false else Decline OutOfFuel).
Proof.
  intros h wg. rewrite (declarative _ _ h wg).
  assert (ne:BottomCompare.same (leaf i) (arr a b)=false) by (destruct a;reflexivity).
  rewrite ne. split;[intuition discriminate|]. intro f.
  unfold raw. now rewrite BottomCheck.conversion,ne.
Qed.

Print Assumptions declarative.
Print Assumptions answer.
Print Assumptions low.
Print Assumptions discrepancy.
Print Assumptions rejection.
Print Assumptions contrast.
