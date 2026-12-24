(** An arbitrary valuation of three parameters can be refined by
    breaking ties among its positive values. The resulting sixteen
    assignments suffice for lower bounds on adaptive rank queries. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis RayLabels RaySmall RayMinimum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import MaskCount AdaptiveSupport.
From Joint Require Import AdaptiveTests.

Definition orders := [[0;0;0];
  [0;0;1];
  [0;1;0];
  [0;1;2];
  [0;2;1];
  [1;0;0];
  [1;0;2];
  [1;2;0];
  [1;2;3];
  [1;3;2];
  [2;0;1];
  [2;1;0];
  [2;1;3];
  [2;3;1];
  [3;1;2];
  [3;2;1]].
Definition reshape (a b c i:nat) := match i with 0 => 0 | 1 => a | 2 => b | _ => c end.
Definition refines (xs ys:list nat) (f:nat -> nat) :=
  f 0 = 0 /\ (forall i j, i <= j -> f i <= f j) /\
  (forall i, 0 < i -> 0 < f i) /\
  forall i, i < 3 -> atn xs i = f (atn ys i).

Lemma transfer xs ys f e :
  refines xs ys f -> admitted 3 e -> val xs e = f (val ys e).
Proof.
  intros [zero [mono [pos same]]].
  assert (join : forall x y, Nat.max (f x) (f y) = f (Nat.max x y)).
  { intros x y. destruct (Nat.le_ge_cases x y) as [le|le].
    - rewrite (Nat.max_r x y le). apply Nat.max_r,mono,le.
    - rewrite (Nat.max_l x y le). apply Nat.max_l,mono,le. }
  unfold admitted. induction e as [|e ih|e ih v jh|e ih v jh|i];
    cbn [vlevel_eval depth vlevel_wf];intros [wf d];[symmetry;assumption|lia| | |apply same,wf].
  - apply Nat.max_lub_iff in d as [a b]. rewrite ih,jh;[apply join|tauto|tauto].
  - apply Nat.max_lub_iff in d as [a b]. rewrite ih,jh by tauto.
    unfold vlevel_imax_nat. destruct (val ys v) as [|n];[now rewrite zero|].
    specialize (pos (S n) (Nat.lt_0_succ _)).
    destruct (f (S n)) eqn:p;[lia|].
    rewrite <-p. apply join.
Qed.

Lemma coordinates xs ys a b c :
  0 < a -> a <= b -> b <= c ->
  atn xs 0 = reshape a b c (atn ys 0) ->
  atn xs 1 = reshape a b c (atn ys 1) ->
  atn xs 2 = reshape a b c (atn ys 2) ->
  refines xs ys (reshape a b c).
Proof.
  intros p q r x y z. split;[reflexivity|]. split.
  - intros [|[|[|i]]] [|[|[|j]]];cbn;lia.
  - split;[intros [|[|[|i]]];cbn;lia|].
    intros [|[|[|i]]] lt;try lia;assumption.
Qed.

Lemma rank xs : exists ys f, In ys orders /\ refines xs ys f.
Proof.
  pose (x:=atn xs 0). pose (y:=atn xs 1). pose (z:=atn xs 2).
  destruct (Nat.eq_dec x 0),(Nat.eq_dec y 0),(Nat.eq_dec z 0).
  - exists [0;0;0],(reshape 1 1 1). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - exists [0;0;1],(reshape z z z). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - exists [0;1;0],(reshape y y y). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - destruct (Nat.le_ge_cases y z).
    + exists [0;1;2],(reshape y z z). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
    + exists [0;2;1],(reshape z y y). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - exists [1;0;0],(reshape x x x). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - destruct (Nat.le_ge_cases x z).
    + exists [1;0;2],(reshape x z z). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
    + exists [2;0;1],(reshape z x x). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - destruct (Nat.le_ge_cases x y).
    + exists [1;2;0],(reshape x y y). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
    + exists [2;1;0],(reshape y x x). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
  - destruct (Nat.le_ge_cases x y).
    + destruct (Nat.le_ge_cases y z).
      * exists [1;2;3],(reshape x y z). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
      * destruct (Nat.le_ge_cases x z).
        -- exists [1;3;2],(reshape x z y). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
        -- exists [2;3;1],(reshape z x y). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
    + destruct (Nat.le_ge_cases x z).
      * exists [2;1;3],(reshape y x z). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
      * destruct (Nat.le_ge_cases y z).
        -- exists [3;1;2],(reshape y z x). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
        -- exists [3;2;1],(reshape z y x). split;[cbn [orders In];auto 18|]. apply coordinates;cbn [atn nth reshape];unfold x,y,z,atn in *;lia.
Qed.

Print Assumptions transfer.
Print Assumptions coordinates.
Print Assumptions rank.
