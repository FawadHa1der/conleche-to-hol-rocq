(** The explicit sort evaluator never exhausts fuel at its normalized
    source entry. Its result has a finite derivation of the source's
    recursive sort equations, including the inclusive left subarray. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyQSort SourceDependencyPivotBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyQSortExecution.
Module Q:=SourceDependencyQSort.
Inductive Sort:list nat->nat->nat->list nat->Prop:=
 |done:forall xs lo hi,hi<=lo->Sort xs lo hi xs
 |stop:forall xs lo hi mid ys,lo<hi->Q.partition xs lo hi=(mid,ys)->hi<=mid->Sort xs lo hi ys
 |more:forall xs lo hi mid ys left out,lo<hi->Q.partition xs lo hi=(mid,ys)->mid<hi->
   Sort ys lo mid left->Sort left(S mid)hi out->Sort xs lo hi out.
Theorem complete fuel:forall xs lo hi,lo<=hi->hi<length xs->hi-lo<fuel->Sort xs lo hi(Q.sort fuel xs lo hi).
Proof.
 induction fuel;intros xs lo hi Bound Inside Enough;[lia|].
 cbn[Q.sort];destruct(lo<?hi)eqn:Test.
 - apply Nat.ltb_lt in Test.
   pose proof(Q.partition_bounds xs lo hi Bound)as Bounds.
   pose proof(SourceDependencyPivotBounds.strict xs lo hi Test Inside)as Strict.
   pose proof(Q.partition_perm xs lo hi)as Perm.
   destruct(Q.partition xs lo hi)as[mid ys]eqn:Partition;cbn[fst snd]in Bounds,Strict,Perm.
   assert(Size:length ys=length xs)by(exact(Permutation_length Perm)).
   assert(Branch:(hi<=?mid)=false)by(apply Nat.leb_gt;exact Strict);rewrite Branch.
   eapply more;[exact Test|exact Partition|exact Strict| |].
   + apply IHfuel;lia.
   + apply IHfuel.
     * lia.
     * rewrite(Permutation_length(Q.sort_perm fuel ys lo mid));lia.
     * lia.
 - apply done;apply Nat.ltb_ge in Test;exact Test.
Qed.
Inductive Runs:list nat->nat->nat->list nat->Prop:=
 |empty:forall lo hi,Runs[]lo hi[]
 |nonempty:forall xs lo hi out,0<length xs->
   Sort xs(Nat.min lo(length xs-1))(Nat.max(Nat.min lo(length xs-1))(Nat.min hi(length xs-1)))out->Runs xs lo hi out.
Theorem source_execution xs lo hi:Runs xs lo hi(Q.run xs lo hi).
Proof.
 destruct xs as[|x rest];[constructor|].
 apply nonempty;[cbn[length];lia|].
 apply complete.
 - apply Nat.le_max_l.
 - apply Nat.max_lub_lt;apply Nat.le_lt_trans with(m:=length(x::rest)-1);try apply Nat.le_min_r;cbn[length];lia.
 - pose proof(Nat.le_min_r hi(length(x::rest)-1)).
   pose proof(Nat.le_min_r lo(length(x::rest)-1)).
   assert(Nat.max(Nat.min lo(length(x::rest)-1))(Nat.min hi(length(x::rest)-1))<=length(x::rest)-1)by(apply Nat.max_lub;assumption).
   cbn[length]in *;lia.
Qed.
End SourceDependencyQSortExecution.
Print Assumptions SourceDependencyQSortExecution.source_execution.
