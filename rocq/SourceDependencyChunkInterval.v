(** Nonempty source chunk intervals determine their unique chunkOf index;
    empty clipped chunks contribute no record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceDependencyChunkIndex SourcePredictionCoverage.
Unset Implicit Arguments.
Module SourceDependencyChunkInterval.
Module I:=SourceDependencyChunkIndex.
Module P:=SourcePredictionCoverage.
Theorem ordered n parts r:I.low n parts r<=I.high n parts r.
Proof. apply Nat.min_le_compat_l;lia. Qed.
Theorem upper n parts r:I.high n parts r<=n.
Proof. apply Nat.le_min_l. Qed.
Lemma raw n parts r key:I.low n parts r<=key->key<I.high n parts r->
 r*P.width n parts<=key /\ key<r*P.width n parts+P.width n parts.
Proof.
 intros Low High;assert(Inside:key<n)by(eapply Nat.lt_le_trans;[exact High|apply upper]).
 unfold I.low in Low;split.
 - destruct(Nat.le_ge_cases n(r*P.width n parts))as[Before|After].
   + rewrite Nat.min_l in Low by exact Before;lia.
   + rewrite Nat.min_r in Low by exact After;exact Low.
 - eapply Nat.lt_le_trans;[exact High|apply Nat.le_min_r].
Qed.
Theorem index n parts r key:0<parts->I.low n parts r<=key->key<I.high n parts r->I.index n parts key=r.
Proof.
 intros Parts Low High;assert(Inside:key<n)by(eapply Nat.lt_le_trans;[exact High|apply upper]).
 pose proof(I.width_positive n parts Parts ltac:(lia))as Width.
 pose proof(raw n parts r key Low High)as R.
 destruct(I.contained n parts key Parts Inside)as[ILow IHigh].
 pose proof(raw n parts(I.index n parts key)key ILow IHigh)as Index.
 destruct(Nat.lt_trichotomy(I.index n parts key)r)as[Before|[Equal|After]];[nia|exact Equal|nia].
Qed.
End SourceDependencyChunkInterval.
Print Assumptions SourceDependencyChunkInterval.index.
