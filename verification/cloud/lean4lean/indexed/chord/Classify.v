(** A unique minimum among numeral triples with each factor >= 2.
    All witnesses have the same query and the same inner declaration. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Least Require DoubleRun.
From Weave Require Pair Iter.
From Weave Require Import Witness.
From Chord Require Triple Execute Rank.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition checks i j k f:=Pair.executes b op b Iter.pass (Triple.top i j k) [] id f.
Definition normal i j k f:=whnf f (Execute.table i j k) [] empty_context (Pair.query id).
Definition eager i j k f:=whnf_method (checker_mode EagerReduction f (Execute.table i j k) [])
  empty_context (Pair.query id).
Definition separates i j k:=checks i j k 2 /\ (forall f,normal i j k f=Decline OutOfFuel) /\
  exists f,eager i j k f=Accept (body id).

Lemma realizes i j k : 1<=k -> (separates i j k <-> Rank.split i j k).
Proof.
  intro pos. unfold separates,checks,Rank.split,normal,eager.
  rewrite Triple.exact. split.
  - intros (_&all&f&yes). specialize (all (Execute.depth i j)).
    rewrite Execute.public,Nat.leb_refl,andb_true_r in all by assumption.
    rewrite Execute.method in yes by assumption. split.
    + apply Nat.leb_gt. destruct (_<=?_) eqn:cut in all;[discriminate|exact cut].
    + apply Nat.leb_le. destruct (_<=?_) eqn:cut in yes;[exact cut|discriminate].
  - intros [over fits]. split;[apply le_n|]. split.
    + intro f. rewrite Execute.public by assumption.
      change normal_whnf_rounds with (whnf_round_limit NormalReduction) in over.
      now rewrite (proj2 (Nat.leb_gt _ _) over).
    + exists (Execute.depth i j). rewrite Execute.method by assumption.
      change eager_whnf_rounds with (whnf_round_limit EagerReduction) in fits.
      now rewrite (proj2 (Nat.leb_le _ _) fits),Nat.leb_refl.
Qed.

Theorem exact i j k : 2<=i -> 2<=j -> 2<=k ->
  (separates i j k <-> (i=2 /\ j=2 /\ 18<=k<=31) \/
    (i=2 /\ j=3 /\ k=4) \/ (i=3 /\ j=2 /\ k=5)).
Proof.
  intros a d e. rewrite (@realizes i j k ltac:(lia)). exact (Rank.exact a d e).
Qed.

Theorem minimum i j k : 2<=i -> 2<=j -> 2<=k -> separates i j k ->
  34<=DoubleRun.size (Triple.top i j k) /\
  (DoubleRun.size (Triple.top i j k)=34 <-> i=2 /\ j=3 /\ k=4).
Proof.
  intros a d e. rewrite (@realizes i j k ltac:(lia)),Triple.linear.
  intro cut. destruct (Rank.minimum a d e cut) as [low unique]. lia.
Qed.

Theorem witness :
  separates 2 3 4 /\ DoubleRun.size (Triple.top 2 3 4)=34 /\
  N.of_nat (Rank.count 2 3 4)=262146%N /\
  (forall f,checks 2 3 4 f <-> 2<=f) /\
  (forall f,normal 2 3 4 f=Decline OutOfFuel) /\
  (forall f,eager 2 3 4 f=if 17<=?f then Accept (body id) else Decline OutOfFuel).
Proof.
  pose proof (proj2 (@realizes 2 3 4 ltac:(lia)) Rank.witness) as yes.
  split;[exact yes|]. split;[now rewrite Triple.linear|].
  split;[exact Rank.cost|]. split;[exact (Triple.exact 2 3 4)|].
  split;[exact (proj1 (proj2 yes))|].
  intro f. unfold eager. rewrite Execute.method by lia.
  pose proof (proj2 Rank.witness) as fits.
  change eager_whnf_rounds with (whnf_round_limit EagerReduction) in fits.
  rewrite (proj2 (Nat.leb_le _ _) fits). reflexivity.
Qed.

Print Assumptions realizes.
Print Assumptions exact.
Print Assumptions minimum.
Print Assumptions witness.
