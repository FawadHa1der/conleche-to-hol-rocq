(** Row compression for levels of successor depth at most six.
    Only the offsets from the given row and zero are observable.
    The same argument handles parameters beyond the end of the row. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.

Definition active (x:list nat) n :=
  exists a i,In a (0::x) /\ i<=6 /\ n=a+i.
Definition preserves x (f:nat->nat) :=
  f 0=0 /\
  (forall a i, In a (0::x) -> i<=6 -> f (a+i)=f a+i) /\
  (forall m n, active x m -> active x n -> m<n -> f m<f n).

Lemma coordinate x j : In (nth j x 0) (0::x).
Proof.
  destruct (lt_dec j (length x)) as [lt|over].
  - right. now apply nth_In.
  - rewrite nth_overflow by lia. now left.
Qed.

Lemma offset x u : exists a i, In a (0::x) /\ i<=depth u /\ val x u=a+i.
Proof.
  assert (zero:In 0 (0::x)) by now left.
  induction u as [|u ih|u ih v jh|u ih v jh|j];cbn [depth vlevel_eval].
  - exists 0,0. auto.
  - destruct ih as (a & i & mem & small & eq). exists a,(S i). split;[assumption|lia].
  - destruct ih as (a & i & mem & small & eq),jh as (b & j & hit & bound & same).
    destruct (Nat.max_dec (val x u) (val x v)) as [->| ->].
    + exists a,i. repeat split;auto;lia.
    + exists b,j. repeat split;auto;lia.
  - destruct ih as (a & i & mem & small & eq),jh as (b & j & hit & bound & same).
    unfold vlevel_imax_nat. destruct (val x v) as [|r].
    + exists 0,0. repeat split;auto;lia.
    + destruct (Nat.max_dec (val x u) (S r)) as [->| ->].
      * exists a,i. repeat split;auto;lia.
      * exists b,j. repeat split;auto;lia.
  - exists (nth j x 0),0. split;[apply coordinate|lia].
Qed.

Lemma visible x u : depth u<=6 -> active x (val x u).
Proof.
  intro dep. destruct (offset x u) as (a & i & mem & small & eq).
  exists a,i. split;[assumption|lia].
Qed.

Section Row.
Variables (x:list nat) (f:nat->nat).
Hypothesis ok : preserves x f.

Lemma ranked m n : active x m -> active x n -> m<n -> f m<f n.
Proof. exact (proj2 (proj2 ok) m n). Qed.

Lemma faithful m n : active x m -> active x n -> (f m=f n <-> m=n).
Proof.
  intros left_ right_. split;[|now intros ->]. intro same.
  destruct (Nat.lt_trichotomy m n) as [lt|[eq|gt]];[|assumption|].
  - pose proof (ranked left_ right_ lt). lia.
  - pose proof (ranked right_ left_ gt). lia.
Qed.

Lemma maximum m n : active x m -> active x n ->
  Nat.max (f m) (f n)=f (Nat.max m n).
Proof.
  intros left_ right_. destruct (Nat.lt_trichotomy m n) as [lt|[->|gt]].
  - pose proof (ranked left_ right_ lt). rewrite !Nat.max_r by lia. reflexivity.
  - now rewrite !Nat.max_id.
  - pose proof (ranked right_ left_ gt). rewrite !Nat.max_l by lia. reflexivity.
Qed.

Lemma conditional m n : active x m -> active x n ->
  vlevel_imax_nat (f m) (f n)=f (vlevel_imax_nat m n).
Proof.
  intros left_ right_. pose proof (proj1 ok) as zero.
  destruct n as [|n].
  - now rewrite zero.
  - assert (base:active x 0) by (exists 0,0;split;[now left|lia]).
    pose proof (ranked base right_ (Nat.lt_0_succ _)).
    pose proof (maximum left_ right_) as top.
    unfold vlevel_imax_nat. destruct (f (S n));[lia|assumption].
Qed.

Lemma increment u : S (depth u)<=6 -> S (f (val x u))=f (S (val x u)).
Proof.
  intro dep. destruct (offset x u) as (a & i & mem & small & eq).
  rewrite eq,<-Nat.add_succ_r. rewrite !(proj1 (proj2 ok)) by (assumption || lia). lia.
Qed.

Theorem transfer u : depth u<=6 -> val (map f x) u=f (val x u).
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|j];cbn [depth vlevel_eval];intro dep.
  - symmetry. exact (proj1 ok).
  - rewrite ih by lia. now apply increment.
  - rewrite ih,jh by lia. apply maximum;apply visible;lia.
  - rewrite ih,jh by lia. apply conditional;apply visible;lia.
  - replace (nth j (map f x) 0) with (nth j (map f x) (f 0))
      by now rewrite (proj1 ok). apply map_nth.
Qed.

Theorem compare u v : depth u<=6 -> depth v<=6 ->
  (val (map f x) u=val (map f x) v <-> val x u=val x v).
Proof.
  intros du dv. rewrite (transfer du),(transfer dv).
  apply faithful;now apply visible.
Qed.
End Row.

Lemma allowed m y z t f : preserves [m;y;z;t] f ->
  (m=0 \/ y=0 /\ z=0 /\ Nat.max 6 (m+2)<t) ->
  (f m=0 \/ f y=0 /\ f z=0 /\ Nat.max 6 (f m+2)<f t).
Proof.
  intros ok [->|[-> [-> gt]]];[left;exact (proj1 ok)|right].
  destruct ok as [zero [move rank]]. repeat split;try assumption.
  assert (signal:active [m;0;0;t] t) by (exists t,0;split;[cbn;tauto|lia]).
  assert (six:active [m;0;0;t] 6) by (exists 0,6;split;[now left|lia]).
  assert (price:active [m;0;0;t] (m+2)) by (exists m,2;split;[now right;left|lia]).
  pose proof (rank _ _ six signal ltac:(lia)).
  pose proof (rank _ _ price signal ltac:(lia)).
  pose proof (move 0 6 ltac:(now left) ltac:(lia)).
  pose proof (move m 2 ltac:(now right;left) ltac:(lia)).
  change (f 6=f 0+6) in H1. lia.
Qed.

Print Assumptions coordinate.
Print Assumptions offset.
Print Assumptions visible.
Print Assumptions ranked.
Print Assumptions faithful.
Print Assumptions maximum.
Print Assumptions conditional.
Print Assumptions increment.
Print Assumptions transfer.
Print Assumptions compare.
Print Assumptions allowed.
