(** Optimizing the split. Excluding every marker differs from excluding
    all outside slots as an enabled bit can itself be the winner. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import WindowCount WindowExact WindowExactCount.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma deficit h k : 0 < h ->
  charge h k + (1+h)*2^h + (1+h+h+k)*2^k =
  (1+h+k)*2^(h+k) + 1 + 2*h.
Proof.
  intro pos. unfold charge,choices. rewrite Nat.pow_add_r.
  assert (x : 2 <= 2^h) by (change (2^1 <= 2^h);apply Nat.pow_le_mono_r;lia).
  assert (y : 1 <= 2^k) by (change (2^0 <= 2^k);apply Nat.pow_le_mono_r;lia).
  destruct (2^h) as [|[|a]],(2^k) as [|b];lia.
Qed.

Lemma transfer h k : 0 < h ->
  charge (S h) k + (h+3)*2^h =
  charge h (S k) + (2*h+k+1)*2^k + 2.
Proof.
  intro pos. pose proof (@deficit h (S k) pos) as a.
  pose proof (@deficit (S h) k ltac:(lia)) as b.
  rewrite Nat.pow_succ_r in a,b by lia. replace (h+S k) with (S h+k) in a by lia. lia.
Qed.

Lemma ascend h k : 0 < h -> h <= k ->
  charge h (S k) < charge (S h) k.
Proof.
  intros pos le. pose proof (@transfer h k pos).
  assert (small : 2^h <= 2^k) by (apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Lemma descend h k : k+2 <= h ->
  charge (S h) k < charge h (S k).
Proof.
  intro le. pose proof (@transfer h k ltac:(lia)).
  assert (large : 4*2^k <= 2^h).
  { change (2^2 * 2^k <= 2^h). rewrite <-Nat.pow_add_r.
    apply Nat.pow_le_mono_r;lia. }
  assert (pos : 1 <= 2^k) by (change (2^0 <= 2^k);apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Lemma cross d :
  if d <? 5 then charge (S (S d)) d < charge (S d) (S d)
  else charge (S d) (S d) < charge (S (S d)) d.
Proof.
  pose proof (@transfer (S d) d ltac:(lia)) as delta.
  rewrite Nat.pow_succ_r in delta by lia.
  destruct (Nat.ltb_spec d 5).
  - assert (pos : 4 <= (5-d)*2^d).
    { destruct d as [|[|d]];try (cbn;lia).
      assert (4 <= 2^S (S d)) by (change (2^2 <= 2^S (S d));apply Nat.pow_le_mono_r;lia).
      nia. }
    nia.
  - nia.
Qed.

Definition best l r :=
  0 < l /\ forall h k, 0 < h -> h+k=l+r -> h <> l ->
    charge h k < charge l r.

Lemma summit l r : 0 < l ->
  (forall h k, 0 < h -> h+S k=l+r -> h<l -> charge h (S k) < charge (S h) k) ->
  (forall h k, h+S k=l+r -> l<=h -> charge (S h) k < charge h (S k)) ->
  best l r.
Proof.
  intros pos up down. split;[assumption|]. intros h k ok sum ne.
  destruct (lt_dec h l) as [a|b].
  - clear ne. revert h ok sum a.
    induction k as [|k ih];intros h ok sum a;[lia|].
    pose proof (@up h k ok sum a) as step.
    destruct (Nat.eq_dec (S h) l) as [eq|away].
    + replace r with k by lia. now rewrite eq in step.
    + exact (Nat.lt_trans _ _ _ step (ih (S h) ltac:(lia) ltac:(lia) ltac:(lia))).
  - assert (high : l<h) by lia. clear ok ne b. revert k sum high.
    induction h as [|h ih];intros k sum high;[lia|].
    pose proof (@down h k ltac:(lia) ltac:(lia)) as step.
    destruct (Nat.eq_dec h l) as [eq|away].
    + replace r with (S k) by lia. now rewrite <-eq.
    + exact (Nat.lt_trans _ _ _ step (ih (S k) ltac:(lia) ltac:(lia))).
Qed.

Theorem best_even d : best (S d) d.
Proof. apply summit;intros;[lia|apply ascend;lia|apply descend;lia]. Qed.

Theorem best_odd d :
  if d <? 5 then best (S d) (S d) else best (S (S d)) d.
Proof.
  pose proof (cross d) as shift.
  destruct (Nat.ltb_spec d 5).
  - apply summit;[lia|intros;apply ascend;lia|].
    intros h k sum ge. destruct (Nat.eq_dec h (S d)) as [->|ne].
    + replace k with d by lia. exact shift.
    + apply descend;lia.
  - apply summit;[lia| |intros;apply descend;lia].
    intros h k pos sum lt. destruct (Nat.eq_dec h (S d)) as [->|ne].
    + replace k with d by lia. exact shift.
    + apply ascend;lia.
Qed.

Print Assumptions deficit.
Print Assumptions transfer.
Print Assumptions ascend.
Print Assumptions descend.
Print Assumptions cross.
Print Assumptions summit.
Print Assumptions best_even.
Print Assumptions best_odd.
