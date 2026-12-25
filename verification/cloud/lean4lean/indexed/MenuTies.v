(** All multiple maxima at fixed width are adjacent pairs. They
    recur infinitely often, beginning with h=4 and h=20. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import MenuSlope MenuSummit.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Theorem tie h k l r : 3<=h+k -> h+k=l+r -> h<l ->
  (best h k /\ best l r <-> l=S h /\ 0<h /\ rate h=2^k).
Proof.
  intros size sum lt. rewrite !criterion by lia. unfold test. split.
  - intros [[pos [many [_ down]]] [_ [extra [[one|up] _]]]];[lia|].
    assert (p:2^(S r)<=2^k) by (apply Nat.pow_le_mono_r;lia).
    pose proof (@rising h (l-1) ltac:(lia)).
    destruct (Nat.eq_dec l (S h));[auto;lia|].
    pose proof (@strict h (l-1) ltac:(lia)). lia.
  - intros [-> [pos match_rate]].
    assert (big:3<=k).
    { destruct (le_dec 3 k);[lia|].
      assert (2^k<=2^2) by (apply Nat.pow_le_mono_r;lia).
      pose proof (small h). lia. }
    replace (S h-1) with h by lia. replace (S r) with k by lia.
    pose proof (@rising (h-1) h ltac:(lia)). pose proof (@rising h (S h) ltac:(lia)).
    assert (2^r<=2^k) by (apply Nat.pow_le_mono_r;lia).
    assert (2^k<=2^(S k)) by (apply Nat.pow_le_mono_r;lia).
    repeat split;lia.
Qed.

Theorem powers h k : rate h=2^k <-> exists j,h+12=2^j /\ k=h-1+j.
Proof.
  unfold rate. split.
  - intro eq. assert (le:h-1<=k).
    { apply (proj2 (Nat.pow_le_mono_r_iff 2 (h-1) k ltac:(lia))).
      rewrite <-eq. nia. }
    exists (k-(h-1)). split;[|lia].
    apply Nat.mul_cancel_r with (2^(h-1));[apply Nat.pow_nonzero;lia|].
    rewrite eq,<-Nat.pow_add_r. f_equal;lia.
  - intros [j [-> ->]]. rewrite Nat.pow_add_r. apply Nat.mul_comm.
Qed.

Theorem family j : 4<=j ->
  let h:=2^j-12 in let r:=h-2+j in best h (S r) /\ best (S h) r.
Proof.
  intros bound h r.
  assert (16<=2^j) by (change (2^4<=2^j);apply Nat.pow_le_mono_r;lia).
  unfold r,h. apply (proj2 (@tie (2^j-12) (S (2^j-12-2+j)) (S (2^j-12)) (2^j-12-2+j) ltac:(lia) ltac:(lia) ltac:(lia))).
  split;[reflexivity|]. split;[lia|]. apply powers. exists j. lia.
Qed.

Example first_pair : best 4 7 /\ best 5 6.
Proof. exact (@family 4 ltac:(lia)). Qed.

Print Assumptions tie.
Print Assumptions powers.
Print Assumptions family.
Print Assumptions first_pair.
