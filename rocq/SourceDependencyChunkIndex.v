(** The source chunkOf division lands in exactly one computed coarse
    chunk. Every dependency below n has an in-range bucket and lies
    between that bucket's actual low/high bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourcePredictionCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyChunkIndex.
Module C:=SourcePredictionCoverage.
Definition index n parts d:=d/C.width n parts.
Definition low n parts bucket:=Nat.min n(bucket*C.width n parts).
Definition high n parts bucket:=Nat.min n(bucket*C.width n parts+C.width n parts).
Lemma width_positive n parts:0<parts->0<n->0<C.width n parts.
Proof. intros Parts Size;pose proof(C.covered n parts Parts);destruct(C.width n parts);nia. Qed.
Theorem bounded n parts d:0<parts->d<n->index n parts d<parts.
Proof.
 intros Parts Inside;pose proof(width_positive n parts Parts ltac:(lia))as Width.
 pose proof(C.covered n parts Parts)as Cover;unfold index;apply Nat.div_lt_upper_bound;nia.
Qed.
Theorem contained n parts d:0<parts->d<n->low n parts(index n parts d)<=d /\ d<high n parts(index n parts d).
Proof.
 intros Parts Inside;pose proof(width_positive n parts Parts ltac:(lia))as Width.
 pose proof(Nat.div_mod d(C.width n parts)ltac:(lia))as Quotient.
 pose proof(Nat.mod_upper_bound d(C.width n parts)ltac:(lia))as Remainder.
 unfold low,high,index;split.
 - eapply Nat.le_trans;[apply Nat.le_min_r|nia].
 - apply Nat.min_glb_lt;[exact Inside|nia].
Qed.
Lemma sequence_at size:forall start k,k<size->nth_error(seq start size)k=Some(start+k).
Proof.
 induction size;intros start[|k]Inside;try lia;cbn[seq nth_error].
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IHsize by lia;f_equal;lia.
Qed.
Theorem actual_chunk n parts d:0<parts->d<n->
 nth_error(C.chunkBounds n parts)(index n parts d)=Some(low n parts(index n parts d),high n parts(index n parts d)).
Proof.
 intros Parts Inside;unfold C.chunkBounds;rewrite nth_error_map,(sequence_at parts 0(index n parts d)(bounded n parts d Parts Inside));reflexivity.
Qed.
End SourceDependencyChunkIndex.
Print Assumptions SourceDependencyChunkIndex.actual_chunk.
