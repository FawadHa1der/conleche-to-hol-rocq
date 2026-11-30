(** Actual completed constant/projection-table reads survive arbitrary
    subsequent interleavings of the promise protocol. This also covers
    cleanup resolution: first wins, so it cannot replace an observed
    value with an empty slot. No all-earlier-slots-ready premise is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDeferredPromiseLookup SourcePromiseArrayHistory
 SourcePromiseProtocol SourcePromiseSlots SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredPromiseReadStable.
Module L:=SourceDeferredPromiseLookup.
Module A:=SourcePromiseArrayHistory.
Module P:=SourcePromiseProtocol.
Theorem slot states out key value:A.Runs L.Slot states out->A.Good L.Slot states->
 L.slot states key=Some value->L.slot out key=Some value.
Proof.
 intros Run Good;destruct(A.history L.Slot states out Run Good)as[Final[Size Saved]].
 unfold L.slot;destruct(nth_error states key)as[state|]eqn:At.
 - destruct(SourcePromiseSlots.read L.Slot L.empty state)as[read|]eqn:Read;[|discriminate].
   intro Equal;injection Equal as Value;subst value.
   assert(Observed:A.Read L.Slot L.empty states key read)by(exists state;split;assumption).
   destruct(Saved L.empty key read Observed)as[after[Lookup Returned]];rewrite Lookup,Returned;reflexivity.
 - intro Equal;injection Equal as Value;subst value.
   assert(Absent:nth_error out key=None)by(apply nth_error_None;rewrite Size;apply nth_error_None;exact At).
   rewrite Absent;reflexivity.
Qed.
Theorem constant hash base states out below name value:A.Runs L.Slot states out->A.Good L.Slot states->
 L.constant hash base states below name=Some value->L.constant hash base out below name=Some value.
Proof.
 intros Run Good;unfold L.constant;destruct(SourceDeferredBase.baseGet hash base name)as[[c[key index]]|];[|auto].
 destruct(c<?below);[|auto];destruct(L.slot states key)as[read|]eqn:Read;[|discriminate].
 rewrite(slot states out key read Run Good Read);auto.
Qed.
Theorem table hash base states out below name value:A.Runs L.Slot states out->A.Good L.Slot states->
 L.table hash base states below name=Some value->L.table hash base out below name=Some value.
Proof.
 intros Run Good;unfold L.table;destruct(SourceDeferredBase.baseGet hash base name)as[[c[key index]]|];[|auto].
 destruct(c<?below);[|auto];destruct(L.slot states key)as[read|]eqn:Read;[|discriminate].
 rewrite(slot states out key read Run Good Read);auto.
Qed.
End SourceDeferredPromiseReadStable.
Print Assumptions SourceDeferredPromiseReadStable.constant.
Print Assumptions SourceDeferredPromiseReadStable.table.
