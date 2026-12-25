(** Fixed costs at the ends of a constant-width slice. The
    exceptional formula at one outside coordinate changes the
    differences on both sides of that coordinate. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import WindowCount MenuCount.
From Joint Require MarkerSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition deep h k :=
  if h=?0 then width h k
  else if k=?0 then (if h=?1 then 3 else MarkerSplit.charge h 0+2)
  else if k=?1 then MarkerSplit.charge h 1+h+4
  else price h k.

Lemma first k : 2<=k -> deep 0 (S k)<deep 1 k.
Proof.
  intro live. assert (many:k+2<=2^k).
  { induction live;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  unfold deep. rewrite (proj2 (Nat.eqb_neq k 0) ltac:(lia)),
    (proj2 (Nat.eqb_neq k 1) ltac:(lia)).
  change (width 0 (S k)<price 1 k). unfold width,price. change (2^(1+1)) with 4.
  assert (k<= (2^k-2)*(4+2*1+k-1)).
  { rewrite <- (Nat.mul_1_r k) at 1. apply Nat.mul_le_mono;lia. }
  lia.
Qed.

Lemma last h : 0<h -> deep (S h) 0<deep h 1.
Proof.
  intro pos. unfold deep. rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),
    (proj2 (Nat.eqb_neq (S h) 1) ltac:(lia)).
  change (MarkerSplit.charge (S h) 0+2<MarkerSplit.charge h 1+h+4).
  pose proof (@MarkerSplit.transfer h 0 pos).
  assert (1<=2^(h-1)) by (change (2^0<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  change (2^0) with 1 in *. nia.
Qed.

Lemma side h : 0<h -> deep (S h) 1 < deep h 2.
Proof.
  intro pos. unfold deep. rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)).
  change (MarkerSplit.charge (S h) 1+S h+4<price h 2).
  unfold price. change (2^2-2) with 2.
  pose proof (@MarkerSplit.transfer h 1 pos) as step. change (2^1) with 2 in step.
  assert (1<=2^(h-1)) by (change (2^0<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  assert (1<=2^(h+1)) by (change (2^0<=2^(h+1));apply Nat.pow_le_mono_r;lia).
  nia.
Qed.

Print Assumptions first.
Print Assumptions last.
Print Assumptions side.
