(** Every source bucket is a finite chain in the shared next-pointer map.
    Bucket disjointness supplies the source label of each visited node. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistBuckets SourceHoistLinks SourceHoistBucketPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistBucketChain.
Theorem exact target size position:
 SourceHoistLinks.Chain(SourceHoistBucketPrefix.link target size)
  (SourceHoistBucketPrefix.head target size position)(SourceHoistBuckets.bucket target size position).
Proof.
 unfold SourceHoistBucketPrefix.head;apply SourceHoistLinks.chain_with;[apply SourceHoistBucketPrefix.distinct|].
 intros node Member;apply SourceHoistBuckets.bucket_members in Member.
 unfold SourceHoistBucketPrefix.link;rewrite(proj2 Member);reflexivity.
Qed.
Theorem member_bound target size position:
 Forall(fun node=>node<size)(SourceHoistBuckets.bucket target size position).
Proof.
 apply Forall_forall;intros node Member;apply SourceHoistBuckets.bucket_members in Member;exact(proj1 Member).
Qed.
End SourceHoistBucketChain.
Print Assumptions SourceHoistBucketChain.exact.
