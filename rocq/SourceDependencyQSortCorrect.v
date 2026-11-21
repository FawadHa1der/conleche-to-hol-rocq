(** Sortedness of the actual pinned median/scan/inclusive-left quicksort.
    The proof derives partition ordering and recursion bounds from the
    implementation; no sorting or adequate-fuel hypothesis is supplied. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencyPivotBounds SourceDependencyPartitionOrder
 SourceDependencySortFrames SourceDependencyScanInvariant.
Unset Implicit Arguments.
Module SourceDependencyQSortCorrect.
Module Q:=SourceDependencyQSort.
Module F:=SourceDependencySortFrames.
Module I:=SourceDependencyScanInvariant.
Definition Sorted(xs:list nat)lo hi:=forall a b,lo<=a->a<=b->b<=hi->nth a xs 0<=nth b xs 0.
Theorem sorted fuel:forall xs lo hi,lo<=hi->hi<length xs->hi-lo<fuel->Sorted(Q.sort fuel xs lo hi)lo hi.
Proof.
 induction fuel;intros xs lo hi Bound Inside Enough;[lia|].
 cbn[Q.sort];destruct(lo<?hi)eqn:Test.
 - apply Nat.ltb_lt in Test.
   pose proof(Q.partition_bounds xs lo hi Bound)as Bounds.
   pose proof(SourceDependencyPivotBounds.strict xs lo hi Test Inside)as Strict.
   pose proof(Q.partition_perm xs lo hi)as Perm.
   pose proof(SourceDependencyPartitionOrder.partition xs lo hi Bound Inside)as Order.
   destruct(Q.partition xs lo hi)as[mid ys];cbn[fst snd]in Bounds,Strict,Perm,Order.
   destruct Order as[Low[Pivot High]].
   set(pivot:=nth hi(Q.median xs lo hi)0)in *.
   assert(Size:length ys=length xs)by(exact(Permutation_length Perm)).
   assert(Branch:(hi<=?mid)=false)by(apply Nat.leb_gt;exact Strict);rewrite Branch.
   set(left:=Q.sort fuel ys lo mid).
   assert(LeftSize:length left=length ys)by(apply Permutation_length;apply Q.sort_perm).
   assert(LeftSorted:Sorted left lo mid)by(apply IHfuel;lia).
   assert(RightSorted:Sorted(Q.sort fuel left(S mid)hi)(S mid)hi)by(apply IHfuel;lia).
   pose proof(F.outside fuel ys lo mid ltac:(lia)ltac:(lia))as LeftFrame;fold left in LeftFrame.
   pose proof(F.outside fuel left(S mid)hi ltac:(lia)ltac:(lia))as RightFrame.
   assert(LeftBound:I.Region left lo(S mid)(fun value=>value<=pivot)).
   {unfold left;apply F.region;try lia;intros j Lower Upper.
    destruct(Nat.eq_dec j mid)as[->|Different].
    - rewrite Pivot;reflexivity.
    - exact(Nat.lt_le_incl _ _(Low j Lower ltac:(lia))). }
   assert(RightBefore:I.Region left(S mid)(S hi)(fun value=>pivot<=value)).
   {intros j Lower Upper;rewrite(LeftFrame j ltac:(lia));apply High;assumption. }
   assert(RightBound:I.Region(Q.sort fuel left(S mid)hi)(S mid)(S hi)(fun value=>pivot<=value)).
   {apply F.region;try lia;exact RightBefore. }
   intros a b Lower AB Upper;destruct(Nat.le_gt_cases b mid)as[Before|After].
   + rewrite(RightFrame a ltac:(lia)),(RightFrame b ltac:(lia));apply LeftSorted;lia.
   + destruct(Nat.le_gt_cases a mid)as[BeforeA|AfterA].
     * rewrite(RightFrame a ltac:(lia));exact(Nat.le_trans _ _ _(LeftBound a Lower ltac:(lia))(RightBound b ltac:(lia)ltac:(lia))).
     * apply RightSorted;lia.
 - apply Nat.ltb_ge in Test;intros a b Lower AB Upper;assert(a=b)by lia;subst b;reflexivity.
Qed.
Theorem all_sorted xs:forall i j,i<=j->j<length xs->nth i(Q.all xs)0<=nth j(Q.all xs)0.
Proof.
 destruct xs as[|x rest];intros i j IJ Inside;[cbn[length]in Inside;lia|].
 unfold Q.all,Q.run;rewrite Nat.min_0_l,Nat.min_id,Nat.max_0_l.
 apply(sorted(length(x::rest))(x::rest)0(length(x::rest)-1));cbn[length]in *;lia.
Qed.
End SourceDependencyQSortCorrect.
Print Assumptions SourceDependencyQSortCorrect.all_sorted.
