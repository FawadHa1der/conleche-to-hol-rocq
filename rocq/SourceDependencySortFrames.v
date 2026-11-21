(** Recursive source quicksort preserves outside values and all common
    value predicates on any interval containing the sorted subarray. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencySortRegions SourceDependencyPartitionFrames SourceDependencyScanInvariant.
Unset Implicit Arguments.
Module SourceDependencySortFrames.
Module Q:=SourceDependencyQSort.
Module F:=SourceDependencySortRegions.
Module P:=SourceDependencyPartitionFrames.
Module I:=SourceDependencyScanInvariant.
Theorem outside fuel:forall xs lo hi,lo<=hi->hi<length xs->F.Outside xs(Q.sort fuel xs lo hi)lo hi.
Proof.
 induction fuel;intros xs lo hi Bound Inside;[intros j Apart;reflexivity|].
 cbn[Q.sort];destruct(lo<?hi);[|intros j Apart;reflexivity].
 pose proof(Q.partition_bounds xs lo hi Bound)as Bounds.
 pose proof(Q.partition_perm xs lo hi)as Perm.
 pose proof(P.partition_frame xs lo hi Bound Inside)as Part.
 destruct(Q.partition xs lo hi)as[mid ys];cbn[fst snd]in Bounds,Perm,Part.
 assert(Size:length ys=length xs)by(exact(Permutation_length Perm)).
 destruct(hi<=?mid)eqn:Branch;[exact Part|apply Nat.leb_gt in Branch].
 pose proof(IHfuel ys lo mid ltac:(lia)ltac:(lia))as Left.
 pose proof(IHfuel(Q.sort fuel ys lo mid)(S mid)hi ltac:(lia)
  ltac:(rewrite(Permutation_length(Q.sort_perm fuel ys lo mid));lia))as Right.
 intros j Apart;rewrite(Right j ltac:(lia)),(Left j ltac:(lia));exact(Part j Apart).
Qed.
Theorem region fuel:forall xs lo hi a b Predicate,lo<=hi->hi<length xs->a<=lo->hi<b->
 I.Region xs a b Predicate->I.Region(Q.sort fuel xs lo hi)a b Predicate.
Proof.
 induction fuel;intros xs lo hi a b Predicate Bound Inside Lower Upper All;[exact All|].
 cbn[Q.sort];destruct(lo<?hi);[|exact All].
 pose proof(Q.partition_bounds xs lo hi Bound)as Bounds.
 pose proof(Q.partition_perm xs lo hi)as Perm.
 pose proof(P.partition_region xs lo hi a b Predicate Bound Inside Lower Upper All)as Part.
 destruct(Q.partition xs lo hi)as[mid ys];cbn[fst snd]in Bounds,Perm,Part.
 assert(Size:length ys=length xs)by(exact(Permutation_length Perm)).
 destruct(hi<=?mid)eqn:Branch;[exact Part|apply Nat.leb_gt in Branch].
 apply IHfuel;try lia.
 - rewrite(Permutation_length(Q.sort_perm fuel ys lo mid));lia.
 - apply IHfuel;try lia;exact Part.
Qed.
End SourceDependencySortFrames.
Print Assumptions SourceDependencySortFrames.region.
