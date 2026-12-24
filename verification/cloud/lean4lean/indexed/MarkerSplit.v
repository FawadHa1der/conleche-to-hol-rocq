(** Include edits won by enabled markers with no live outside slot.
    Relative to the old split the additional h(2^(h-1)-1) terms
    move the optimum by up to one slot. Both transitions are strict. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import WindowExactCount.
From Joint Require WindowExactSplit.
Set Implicit Arguments.
Unset Strict Implicit.

Definition charge h k := WindowExactCount.charge h k + (h*2^(h-1)-h).

Lemma marker_cost h :
  (h*2^(h-1)-h) + h = h*2^(h-1).
Proof.
  assert (one : 1 <= 2^(h-1))
    by (change (2^0 <= 2^(h-1));apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Lemma deficit h k : 0 < h ->
  charge h k + (h+2)*2^(h-1) + (1+h+h+k)*2^k =
  (1+h+k)*2^(h+k) + 1 + h.
Proof.
  intro pos. pose proof (@WindowExactSplit.deficit h k pos) as eq.
  pose proof (marker_cost h).
  assert (twice : 2^h = 2*2^(h-1)).
  { rewrite <-Nat.pow_succ_r by lia. f_equal. lia. }
  unfold charge. nia.
Qed.

Lemma transfer h k : 0 < h ->
  charge (S h) k + (h+4)*2^(h-1) =
  charge h (S k) + (2*h+k+1)*2^k + 1.
Proof.
  intro pos. pose proof (@WindowExactSplit.transfer h k pos).
  pose proof (marker_cost h). pose proof (marker_cost (S h)).
  assert (twice : 2^h = 2*2^(h-1)).
  { rewrite <-Nat.pow_succ_r by lia. f_equal. lia. }
  unfold charge. replace (S h - 1) with h in * by lia. nia.
Qed.

Lemma ascend h k : 0 < h -> h <= k ->
  charge h (S k) < charge (S h) k.
Proof.
  intros pos le. pose proof (@transfer h k pos).
  assert (small : 2*2^(h-1) <= 2^k).
  { rewrite <-Nat.pow_succ_r by lia. apply Nat.pow_le_mono_r;lia. }
  nia.
Qed.

Lemma descend h k : k+3 <= h ->
  charge (S h) k < charge h (S k).
Proof.
  intro le. pose proof (@transfer h k ltac:(lia)).
  assert (large : 4*2^k <= 2^(h-1)).
  { change (2^2 * 2^k <= 2^(h-1)). rewrite <-Nat.pow_add_r.
    apply Nat.pow_le_mono_r;lia. }
  assert (pos : 1 <= 2^k) by (change (2^0 <= 2^k);apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

(** At h = k+1 the gain is (2k-2) 2^k + 1. *)
Lemma odd_step k :
  if k <? 1 then charge (S (S k)) k < charge (S k) (S k)
  else charge (S k) (S k) < charge (S (S k)) k.
Proof.
  pose proof (@transfer (S k) k ltac:(lia)) as delta.
  replace (S k-1) with k in delta by lia.
  destruct (Nat.ltb_spec k 1).
  - assert (k=0) by lia. subst k. cbn. lia.
  - nia.
Qed.

(** At h = k+2 the gain is (k-7) 2^k + 1. *)
Lemma even_step k :
  if k <? 7 then charge (S (S (S k))) k < charge (S (S k)) (S k)
  else charge (S (S k)) (S k) < charge (S (S (S k))) k.
Proof.
  pose proof (@transfer (S (S k)) k ltac:(lia)) as delta.
  replace (S (S k)-1) with (S k) in delta by lia.
  rewrite Nat.pow_succ_r in delta by lia.
  destruct (Nat.ltb_spec k 7).
  - assert (two : 2 <= (7-k)*2^k).
    { destruct k as [|k];[cbn;lia|].
      assert (bound : 2^1 <= 2^S k) by (apply Nat.pow_le_mono_r;lia).
      change (2 <= 2^S k) in bound. nia. }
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

Theorem best_even d :
  if d <? 8 then best (S d) d else best (S (S d)) (d-1).
Proof.
  destruct d as [|d].
  - change (best 1 0). split;intros;lia.
  - pose proof (even_step d) as shift.
    destruct (Nat.ltb_spec (S d) 8) as [less|more].
    + rewrite (proj2 (Nat.ltb_lt d 7) ltac:(lia)) in shift.
      apply summit;[lia|intros;apply ascend;lia|].
      intros h k sum ge. destruct (Nat.eq_dec h (S (S d))) as [->|ne].
      * replace k with d by lia. exact shift.
      * apply descend;lia.
    + rewrite (proj2 (Nat.ltb_ge d 7) ltac:(lia)) in shift.
      replace (S d-1) with d by lia.
      apply summit;[lia| |intros;apply descend;lia].
      intros h k pos sum lt. destruct (Nat.eq_dec h (S (S d))) as [->|ne].
      * replace k with d by lia. exact shift.
      * apply ascend;lia.
Qed.

Theorem best_odd d :
  if d <? 1 then best (S d) (S d) else best (S (S d)) d.
Proof.
  pose proof (odd_step d) as shift.
  destruct (Nat.ltb_spec d 1).
  - apply summit;[lia|intros;apply ascend;lia|].
    intros h k sum ge. destruct (Nat.eq_dec h (S d)) as [->|ne].
    + replace k with d by lia. exact shift.
    + apply descend;lia.
  - apply summit;[lia| |intros;apply descend;lia].
    intros h k pos sum lt. destruct (Nat.eq_dec h (S d)) as [->|ne].
    + replace k with d by lia. exact shift.
    + apply ascend;lia.
Qed.

Print Assumptions marker_cost.
Print Assumptions deficit.
Print Assumptions transfer.
Print Assumptions ascend.
Print Assumptions descend.
Print Assumptions odd_step.
Print Assumptions even_step.
Print Assumptions summit.
Print Assumptions best_even.
Print Assumptions best_odd.
