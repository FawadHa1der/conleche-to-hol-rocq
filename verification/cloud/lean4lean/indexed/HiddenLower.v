(** Adaptive lower bound for depth-zero imax elimination. On the
    full maximum transcript each query can discharge at most one
    singleton obligation. With no spare query the last singleton
    leaves its mask indistinguishable from the omitted maximum. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel AxisPrefixDetect HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma single_dec U i xs : {single U i xs} + {~single U i xs}.
Proof.
  destruct (Nat.eq_dec (nth i xs 0) 0) as [zero|pos];[right;intros [p _];lia|].
  assert (choice : forall j, {j = i \/ nth j xs 0 = 0} + {~(j = i \/ nth j xs 0 = 0)}).
  { intro j. destruct (Nat.eq_dec j i),(Nat.eq_dec (nth j xs 0) 0);tauto. }
  destruct (@Forall_dec _ _ choice (seq 0 U)) as [all|bad].
  - left. split;[lia|]. intros j lt ne.
    destruct (proj1 (Forall_forall _ _) all j ltac:(apply in_seq;lia));tauto.
  - right. intros [_ rest]. apply bad,Forall_forall.
    intros j m. apply in_seq in m. destruct (Nat.eq_dec j i);[now left|right;apply rest;lia].
Qed.

Lemma last_reply n (t:machine n) x y : n = 0 -> run t x = run t y.
Proof. destruct t;[reflexivity|discriminate]. Qed.

Section Count.
Variables (U:nat) (f:VLevel) (omit mask:nat -> VLevel).
Hypothesis off : forall i xs, i < U -> ~ single U i xs -> val xs (mask i) = val xs f.
Hypothesis on_axis : forall i j xs, i < U -> j < U -> single U j xs ->
  val xs (mask i) = val xs (omit i).

(** This invariant only assumes correct answers for f and the
    remaining masks. At equality it exhibits a rejected omission. *)
Lemma tight n (t:machine n) : forall s,
  NoDup s -> (forall i, In i s -> i < U) ->
  run t f = true -> (forall i, In i s -> run t (mask i) = false) ->
  length s <= n /\ (length s = n -> 0 < n -> exists i, In i s /\ run t (omit i) = false).
Proof.
  induction t as [b|n xs next ih];intros s distinct scope yes no.
  - destruct s as [|i s];[cbn;lia|]. specialize (no i (or_introl eq_refl)).
    cbn in yes,no. congruence.
  - cbn [run] in yes,no |- *.
    destruct (@Exists_dec _ (fun i => single U i xs) s (fun i => single_dec U i xs))
      as [hit|miss].
    + apply Exists_exists in hit as [i [mem axis]].
      pose proof (scope i mem) as bound.
      destruct (in_split _ _ mem) as (l & r & eq). subst s.
      destruct (NoDup_remove _ _ _ distinct) as [nd absent].
      assert (sub : incl (l ++ r) (l ++ i :: r)).
      { intros j m. apply in_app_or in m. apply in_or_app. cbn. tauto. }
      assert (share : forall j, In j (l ++ r) -> val xs (mask j) = val xs f).
      { intros j m. apply off;[apply scope,sub,m|]. intro other.
        pose proof (unique bound axis other) as eq. subst j. contradiction. }
      assert (reject : forall j, In j (l ++ r) -> run (next (val xs f)) (mask j) = false).
      { intros j m. rewrite <- (share j m). apply no,sub,m. }
      destruct (ih _ _ nd (fun j m => scope j (sub j m)) yes reject) as [le forced].
      rewrite !length_app in *. cbn [length] in *.
      split;[lia|]. intros len pos. destruct (Nat.eq_dec n 0) as [end_now|more].
      * exists i. split;[assumption|]. specialize (no i mem).
        rewrite (@on_axis i i xs bound bound axis) in no.
        exact (eq_trans (@last_reply n (next (val xs (omit i))) (omit i) (mask i) end_now) no).
      * destruct (forced ltac:(lia) ltac:(lia)) as [j [m err]].
        exists j. split;[apply sub,m|].
        rewrite <- (@on_axis j i xs (scope j (sub j m)) bound axis),(share j m).
        exact err.
    + assert (reject : forall i, In i s -> run (next (val xs f)) (mask i) = false).
      { intros i m. assert (other : ~ single U i xs).
        { intro h. apply miss,Exists_exists. now exists i. }
        rewrite <- (@off i xs (scope i m) other). apply no,m. }
      destruct (ih _ _ distinct scope yes reject) as [le _]. lia.
Qed.
End Count.

Theorem lower U n (t:machine n) (f:VLevel) (omit mask:nat -> VLevel) :
  2 <= U -> solves U t ->
  (vlevel_wf U f /\ depth f = 0 /\ recognize U f = true) ->
  (forall i, i < U -> vlevel_wf U (omit i) /\ depth (omit i) = 0 /\ recognize U (omit i) = true) ->
  (forall i, i < U -> vlevel_wf U (mask i) /\ depth (mask i) = 0 /\ recognize U (mask i) = false) ->
  (forall i xs, i < U -> ~ single U i xs -> val xs (mask i) = val xs f) ->
  (forall i j xs, i < U -> j < U -> single U j xs -> val xs (mask i) = val xs (omit i)) ->
  U < n.
Proof.
  intros arity good (wf & zero & yes) omits masks off axis.
  assert (scope : forall i, In i (seq 0 U) -> i < U) by (intros i m;apply in_seq in m;lia).
  assert (full : run t f = true) by (rewrite (good f wf zero);assumption).
  assert (reject : forall i, In i (seq 0 U) -> run t (mask i) = false).
  { intros i m. destruct (masks i (scope i m)) as (w & z & no). now rewrite (good _ w z). }
  destruct (@tight U f omit mask off axis n t _ (seq_NoDup U 0) scope full reject)
    as [le clash].
  rewrite length_seq in le,clash.
  destruct (Nat.eq_dec U n) as [exactly|more];[|lia].
  destruct (clash exactly ltac:(lia)) as [i [m failed]].
  destruct (omits i (scope i m)) as (w & z & ok).
  rewrite (good _ w z),ok in failed. discriminate.
Qed.

Print Assumptions single_dec.
Print Assumptions last_reply.
Print Assumptions tight.
Print Assumptions lower.
