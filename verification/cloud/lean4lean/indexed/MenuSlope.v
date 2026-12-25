(** At fixed width the deep fixed-list cost is a constant minus
    two strictly convex penalties. All equalities are over naturals. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import MenuCount.
From Joint Require MarkerSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma deficit h k : 0<h -> 0<k ->
  price h k+(h+10)*2^(h-1)+2*2^k+2*(h+k)=(h+k+3)*2^(h+k)+6.
Proof.
  intros pos live. unfold price.
  pose proof (@MarkerSplit.deficit h k pos).
  assert (twice:2^h=2*2^(h-1)) by (rewrite <-Nat.pow_succ_r by lia;f_equal;lia).
  assert (large:2<=2^k) by (change (2^1<=2^k);apply Nat.pow_le_mono_r;lia).
  rewrite Nat.pow_add_r,twice in H. rewrite !Nat.pow_add_r,twice. change (2^1) with 2. clear twice. nia.
Qed.

Lemma move h k : 0<h -> 0<k ->
  price (S h) k+(h+12)*2^(h-1)=price h (S k)+2^(S k).
Proof.
  intros pos live.
  pose proof (@deficit (S h) k ltac:(lia) live) as right.
  pose proof (@deficit h (S k) pos ltac:(lia)) as left.
  replace (S h+k) with (h+S k) in right by lia.
  replace (S h-1) with h in right by lia.
  assert (twice:2^h=2*2^(h-1)) by (rewrite <-Nat.pow_succ_r by lia;f_equal;lia).
  rewrite (Nat.pow_succ_r 2 k) in left |- * by lia. nia.
Qed.

Definition rate h := (h+12)*2^(h-1).

Lemma rising h j : h<=j -> rate h<=rate j.
Proof. intro le. unfold rate. apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_r;lia]. Qed.

Lemma strict h j : h<j -> rate h<rate j.
Proof.
  intro lt. unfold rate. apply Nat.lt_le_trans with ((j+12)*2^(h-1)).
  - assert (0<2^(h-1)) by (pose proof (Nat.pow_nonzero 2 (h-1) ltac:(lia));lia). nia.
  - apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia.
Qed.

Print Assumptions deficit.
Print Assumptions move.
Print Assumptions rising.
Print Assumptions strict.
