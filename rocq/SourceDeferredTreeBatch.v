(** Source release inserts its remaining ready records by foldl. The
    exact tree cardinality matches deferredN's batch increment whenever
    the records are distinct and not already queued. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTreeCore SourceTreeSet SourceDeferredTreeValues.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredTreeBatch.
Module T:=SourceTreeSet.
Module V:=SourceDeferredTreeValues.
Definition run records t:=fold_left(fun current key=>V.insert key current)records t.
Definition Fresh records t:=NoDup records /\ forall key,In key records->~In key(keys t).
Theorem complete records:forall t,T.WellFormed t->Fresh records t->
 T.WellFormed(run records t) /\
 (forall x,In x(keys(run records t))<->In x records \/ In x(keys t)) /\
 size(run records t)=size t+length records.
Proof.
 induction records as[|key rest IH];intros t Good[Distinct Absent].
 - cbn[run fold_left];split;[exact Good|split;[intro x;cbn[In];tauto|cbn[length];lia]].
 - inversion Distinct as[|h hs NotInRest RestDistinct];subst h hs.
   destruct(V.inserted key t Good)as[NextGood[NextMembers NextSize]].
   assert(Missing:contains key t=false).
   {destruct(contains key t)eqn:Found;[|reflexivity].
    exfalso;apply(Absent key ltac:(left;reflexivity));apply contains_sound;exact Found. }
   rewrite Missing in NextSize.
   assert(NextFresh:Fresh rest(V.insert key t)).
   {split;[exact RestDistinct|intros x Member InNext];apply NextMembers in InNext;destruct InNext as[Equal|InOld].
    - subst x;contradiction.
    - apply(Absent x ltac:(right;exact Member));exact InOld. }
   destruct(IH(V.insert key t)NextGood NextFresh)as[Valid[Members Size]].
   change(T.WellFormed(run rest(V.insert key t)) /\
    (forall x,In x(keys(run rest(V.insert key t)))<->In x(key::rest) \/ In x(keys t)) /\
    size(run rest(V.insert key t))=size t+length(key::rest)).
   split;[exact Valid|split;[intro x;rewrite Members,NextMembers;cbn[In];intuition congruence|cbn[length];lia]].
Qed.
End SourceDeferredTreeBatch.
Print Assumptions SourceDeferredTreeBatch.complete.
