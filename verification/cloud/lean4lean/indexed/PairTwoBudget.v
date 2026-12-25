(** The high tickets missing one outside coordinate leave room for
    a binary query on every support omitting that coordinate.
    Two markers are essential for this particular upper estimate. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import WindowCount.
From Joint Require FilterCount FilterBudget MarkerSplit PeakCount.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma savings h k : 2<=h -> 0<k ->
  (1+h+h+k)*2^k+k <= (h+k)*2^(h+k-1)+h.
Proof.
  intros many live. replace (h+k-1) with (h-1+k) by lia.
  rewrite Nat.pow_add_r.
  assert (two:2<=2^(h-1)) by
    (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  assert (one:1<=2^k) by (change (2^0<=2^k);apply Nat.pow_le_mono_r;lia).
  apply Nat.le_trans with ((h+k)*(2*2^k)+h).
  - nia.
  - apply Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.mul_le_mono_r. exact two.
Qed.

Theorem room h k j : 2<=h -> j<k ->
  length (FilterBudget.short h k j)+2^(h+k)+S k<=MarkerSplit.charge h k.
Proof.
  intros many lt. pose proof (@FilterBudget.dropped h k j lt) as bound.
  unfold width in bound.
  rewrite (proj2 (@FilterCount.count (h+k) (h+j) ltac:(lia))) in bound.
  pose proof (@PeakCount.gain h k ltac:(lia)).
  pose proof (@savings h k many ltac:(lia)). lia.
Qed.

Example one_marker :
  MarkerSplit.charge 1 1<length (FilterBudget.short 1 1 0)+2^(1+1)+S 1.
Proof. vm_compute. lia. Qed.

Print Assumptions savings.
Print Assumptions room.
Print Assumptions one_marker.
