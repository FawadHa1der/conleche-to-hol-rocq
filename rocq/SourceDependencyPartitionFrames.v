(** Executed scan/partition preserves every outside value and every
    common predicate on a containing interval. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencySortSwap SourceDependencySortRegions SourceDependencyScanInvariant.
Unset Implicit Arguments.
Module SourceDependencyPartitionFrames.
Module Q:=SourceDependencyQSort.
Module S:=SourceDependencySortSwap.
Module F:=SourceDependencySortRegions.
Module I:=SourceDependencyScanInvariant.
Theorem scan_frame fuel:forall xs lo pivot i k hi,
 lo<=i->i<=k->k+fuel=hi->hi<length xs->F.Outside xs(snd(Q.scan fuel xs pivot i k hi))lo hi.
Proof.
 induction fuel;intros xs lo pivot i k hi Lower Order Span Inside.
 - cbn[Q.scan snd];apply F.swap_frame;lia.
 - cbn[Q.scan];destruct(nth k xs 0<?pivot).
   + pose proof(IHfuel(S.swap nat xs i k)lo pivot(S i)(S k)hi ltac:(lia)ltac:(lia)ltac:(lia)
      ltac:(rewrite S.size;exact Inside))as Frame.
     intros j Apart;rewrite(Frame j Apart);exact(F.swap_frame xs lo hi i k Lower ltac:(lia)ltac:(lia)ltac:(lia)Inside j Apart).
   + apply IHfuel;lia.
Qed.
Theorem scan_region fuel:forall xs pivot i k hi a b P,
 a<=i->i<=k->k+fuel=hi->hi<length xs->hi<b->I.Region xs a b P->
 I.Region(snd(Q.scan fuel xs pivot i k hi))a b P.
Proof.
 induction fuel;intros xs pivot i k hi a b P Lower Order Span Inside Upper All.
 - cbn[Q.scan snd];apply F.swap_region;try lia;exact All.
 - cbn[Q.scan];destruct(nth k xs 0<?pivot).
   + apply IHfuel;try(rewrite S.size;lia);try lia.
     apply F.swap_region;try lia;exact All.
   + apply IHfuel;try lia;exact All.
Qed.
Theorem partition_frame xs lo hi:lo<=hi->hi<length xs->F.Outside xs(snd(Q.partition xs lo hi))lo hi.
Proof.
 intros Bound Inside;unfold Q.partition.
 pose proof(scan_frame(hi-lo)(Q.median xs lo hi)lo(nth hi(Q.median xs lo hi)0)lo lo hi
  ltac:(lia)ltac:(lia)ltac:(lia)ltac:(rewrite(Permutation_length(Q.median_perm xs lo hi));exact Inside))as Frame.
 intros j Apart;rewrite(Frame j Apart);exact(F.median_frame xs lo hi Bound Inside j Apart).
Qed.
Theorem partition_region xs lo hi a b P:lo<=hi->hi<length xs->a<=lo->hi<b->I.Region xs a b P->
 I.Region(snd(Q.partition xs lo hi))a b P.
Proof.
 intros Bound Inside Lower Upper All;unfold Q.partition;apply scan_region;try lia.
 - rewrite(Permutation_length(Q.median_perm xs lo hi));exact Inside.
 - apply F.median_region;assumption.
Qed.
End SourceDependencyPartitionFrames.
Print Assumptions SourceDependencyPartitionFrames.partition_frame.
Print Assumptions SourceDependencyPartitionFrames.partition_region.
