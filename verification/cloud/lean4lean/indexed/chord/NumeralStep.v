(** LeanPort consumes both binders of the numeral in one batch.
    The remaining spine survives, even when the chosen seed is a
    lambda and the numeral is zero. No operand needs to be closed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows BottomView.
From Beta Require Batch.
From Weave Require Prefix.
From Chord Require Triple.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma fill k u y :
  instantiate_many (body (Triple.iter k (var 1) (var 0))) [body y;body u]=
    body (Triple.iter k u y).
Proof.
  induction k as [|k ih];[reflexivity|].
  exact (f_equal (EApp (body u)) ih).
Qed.

Lemma batch a k u y xs :
  core_beta (body (Triple.num a k)) (body u::body y::xs)=
    core_apps (body (Triple.iter k u y)) xs.
Proof.
  unfold Triple.num. rewrite !BottomView.lambda.
  change (core_beta_collect (body (Triple.iter k (var 1) (var 0))) xs [body y;body u]=
    core_apps (body (Triple.iter k u y)) xs).
  destruct xs as [|v xs].
  - now rewrite Batch.finish,fill.
  - rewrite Batch.neutral by now destruct k. now rewrite fill.
Qed.

Theorem spine a k h u y z xs :
  Prefix.trace h (core_apps (body (Triple.iter k u y)) xs) z ->
  Prefix.trace (S h) (core_apps (body (Triple.num a k)) (body u::body y::xs)) z.
Proof.
  rewrite <-(@batch a k u y xs). unfold Triple.num. rewrite BottomView.lambda.
  apply Prefix.step.
Qed.

Lemma zero a k h u y z :
  Prefix.trace h (body (Triple.iter k u y)) z ->
  Prefix.trace (S h) (body (Arrows.app (Arrows.app (Triple.num a k) u) y)) z.
Proof. exact (@spine a k h u y z []). Qed.

Lemma one a k h u y z v :
  Prefix.trace h (body (Arrows.app (Triple.iter k u y) v)) z ->
  Prefix.trace (S h) (body (Arrows.app (Arrows.app (Arrows.app (Triple.num a k) u) y) v)) z.
Proof. exact (@spine a k h u y z [body v]). Qed.

Lemma two a k h u y z v w :
  Prefix.trace h (body (Arrows.app (Arrows.app (Triple.iter k u y) v) w)) z ->
  Prefix.trace (S h)
    (body (Arrows.app (Arrows.app (Arrows.app (Arrows.app (Triple.num a k) u) y) v) w)) z.
Proof. exact (@spine a k h u y z [body v;body w]). Qed.

Print Assumptions fill.
Print Assumptions batch.
Print Assumptions spine.
Print Assumptions zero.
Print Assumptions one.
Print Assumptions two.
