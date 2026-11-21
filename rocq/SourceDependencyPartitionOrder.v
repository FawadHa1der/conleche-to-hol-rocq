(** The executed qpartition returns its pivot between two ordered
    regions. This theorem uses the concrete median and scan, not a
    supplied partition contract. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencyScanInvariant.
Unset Implicit Arguments.
Module SourceDependencyPartitionOrder.
Module Q:=SourceDependencyQSort.
Module I:=SourceDependencyScanInvariant.
Definition Ordered xs lo mid hi pivot:=I.Region xs lo mid(fun value=>value<pivot) /\
 nth mid xs 0=pivot /\ I.Region xs(S mid)(S hi)(fun value=>pivot<=value).
Theorem scan fuel:forall xs lo i k hi pivot,I.Invariant xs lo i k hi pivot->k+fuel=hi->
 Ordered(snd(Q.scan fuel xs pivot i k hi))lo(fst(Q.scan fuel xs pivot i k hi))hi pivot.
Proof.
 induction fuel;intros xs lo i k hi pivot Inv Span.
 - assert(k=hi)by lia;subst k;apply I.finish;exact Inv.
 - cbn[Q.scan];destruct(nth k xs 0<?pivot)eqn:Less.
   + apply IHfuel;[apply I.smaller;[exact Inv|lia|apply Nat.ltb_lt;exact Less]|lia].
   + apply IHfuel;[apply I.not_smaller;[exact Inv|lia|apply Nat.ltb_ge;exact Less]|lia].
Qed.
Theorem partition xs lo hi:lo<=hi->hi<length xs->
 Ordered(snd(Q.partition xs lo hi))lo(fst(Q.partition xs lo hi))hi(nth hi(Q.median xs lo hi)0).
Proof.
 intros Bound Inside;unfold Q.partition;apply scan;[|lia].
 repeat split;try lia.
 - rewrite(Permutation_length(Q.median_perm xs lo hi));exact Inside.
 - intros j Lower Upper;lia.
 - intros j Lower Upper;lia.
Qed.
End SourceDependencyPartitionOrder.
Print Assumptions SourceDependencyPartitionOrder.partition.
