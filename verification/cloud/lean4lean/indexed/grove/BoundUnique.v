(** No two generation paths produce the same syntax. The split
    position is determined by the exact weight of the left operand. *)
From Stdlib Require Import List Arith Lia.
From Grove Require Import Forest BoundEnum.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma flatten {A B:Type} (f:A->list B) xs :
  NoDup xs -> (forall i, NoDup (f i)) ->
  (forall i j z,In z (f i) -> In z (f j) -> i=j) ->
  NoDup (flat_map f xs).
Proof.
  intros distinct each far. induction distinct as [|x xs fresh _ ih];[constructor|].
  cbn [flat_map]. apply NoDup_app;[apply each|exact ih|].
  intros z left right. apply in_flat_map in right as (j&mem&other).
  apply fresh. now rewrite (far x j z left other).
Qed.

Lemma pairwise {A B C:Type} (build:A->B->C) (xs:list A) (ys:list B) :
  (forall i x j y,build i x=build j y -> i=j /\ x=y) ->
  NoDup xs -> NoDup ys -> NoDup (cross build xs ys).
Proof.
  intros inject dx dy. unfold cross. apply flatten;[exact dx| |].
  - intro i. induction dy as [|y ys fresh _ ih];[constructor|].
    cbn [map]. constructor;[|exact ih]. intro mem.
    apply in_map_iff in mem as (z&e&ok).
    apply fresh. now rewrite <-(proj2 (inject _ _ _ _ e)).
  - intros i j z one two. apply in_map_iff in one as (l&<-&_).
    apply in_map_iff in two as (r&eq&_). symmetry. exact (proj1 (inject _ _ _ _ eq)).
Qed.

Lemma fork_weight f w i q : In q (fork (blocks f) w i) ->
  exists l r,q=join l r /\ weight l=i.
Proof.
  unfold fork. rewrite member. intros (l&r&left&_&->).
  exists l,r. split;[reflexivity|now apply blocks_weight in left].
Qed.

Lemma blocks_unique f w : NoDup (blocks f w).
Proof.
  induction f as [|f ih] in w|-*;[constructor|].
  cbn [blocks]. apply NoDup_app.
  - unfold leaf. destruct (2<=?w);repeat constructor;cbn;tauto.
  - apply flatten;[apply seq_NoDup| |].
    + intro i. unfold fork. apply pairwise;[intros;split;congruence|apply ih|apply ih].
    + intros i j q l r. apply fork_weight in l as (a&b&->&left).
      apply fork_weight in r as (u&v&eq&right). congruence.
  - intros q l r. apply in_flat_map in r as (i&_&ok).
    apply fork_weight in ok as (a&b&->&_).
    unfold leaf in l. destruct (2<=?w);[destruct l as [eq|[]];discriminate|contradiction].
Qed.

Lemma row_weight f i ys x : In x (row f i ys) ->
  exists q y,x=push q y /\ weight q=i.
Proof.
  unfold row. rewrite member. intros (q&y&left&_&->).
  exists q,y. split;[reflexivity|now apply blocks_weight in left].
Qed.

Lemma first_unique w : NoDup (start w).
Proof. unfold start. destruct (w=?0);repeat constructor;cbn;tauto. Qed.

Lemma inputs_unique f w : NoDup (inputs f w).
Proof.
  induction f as [|f ih] in w|-*;[apply first_unique|].
  cbn [inputs]. apply NoDup_app;[apply first_unique| |].
  - apply flatten;[apply seq_NoDup| |].
    + intro i. unfold row. apply pairwise;[intros;split;congruence|apply blocks_unique|apply ih].
    + intros i j q l r. apply row_weight in l as (a&b&->&left).
      apply row_weight in r as (u&v&eq&right). congruence.
  - intros x l r. apply in_flat_map in r as (i&_&ok).
    apply row_weight in ok as (a&b&->&_).
    unfold start in l. destruct (w=?0);[destruct l as [eq|[]];discriminate|contradiction].
Qed.

Theorem unique w : NoDup (through w).
Proof.
  unfold through. apply flatten;[apply seq_NoDup|apply inputs_unique|].
  intros i j x l r. apply inputs_bill in l. apply inputs_bill in r. congruence.
Qed.

Print Assumptions flatten.
Print Assumptions pairwise.
Print Assumptions fork_weight.
Print Assumptions blocks_unique.
Print Assumptions row_weight.
Print Assumptions first_unique.
Print Assumptions inputs_unique.
Print Assumptions unique.
