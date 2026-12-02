(** Every completed resolveAll walk makes every slot readable, even when
    the individual resolver calls followed different finite interleavings
    from the constructive progress witness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseProtocol SourcePromiseSlots SourcePromiseCompletedValue
 SourcePromiseConcurrentCleanup.
Unset Implicit Arguments.
Module SourcePromiseCleanupObserved.
Theorem readable A empty owner before after:
 SourcePromiseConcurrentCleanup.Walk A empty owner before after->
 Forall(SourcePromiseProtocol.Good A)before->
 Forall(fun cell=>exists value,SourcePromiseSlots.read A empty cell=Some value)after.
Proof.
 intro Walk;induction Walk as[|cell rest out tail Call Walk IH];intro Good;[constructor|].
 inversion Good as[|head remaining Valid Rest];subst.
 constructor;[|apply IH;exact Rest].
 destruct(SourcePromiseCompletedValue.returned A owner(Some empty)cell out Valid Call)as[stored Stored].
 unfold SourcePromiseSlots.read;rewrite Stored;destruct stored;eexists;reflexivity.
Qed.
End SourcePromiseCleanupObserved.
Print Assumptions SourcePromiseCleanupObserved.readable.
