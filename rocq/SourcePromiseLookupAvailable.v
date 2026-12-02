(** Earlier resolved slot thunks suffice for every worker-view query.
    Availability is about actual replies, without prescribing their values.
    Duplicate names and zero-sized records use the checked prediction bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredPromiseLookup SourceDeferredBase SourcePromiseSlots
 SourcePromiseProtocol SourcePredictionLookup SourcePredictionPast SourceSkelCounters SourcePromiseFinePhase.
Unset Implicit Arguments.
Module SourcePromiseLookupAvailable.
Definition Before bound states:=forall key,key<bound->exists answer,SourceDeferredPromiseLookup.slot states key=Some answer.
Theorem constant ds hash parts key states:0<parts->Before key states->forall name,
 exists answer,SourceDeferredPromiseLookup.constant hash(SourcePromiseFinePhase.base ds hash parts)states(SourcePromiseFinePhase.below ds key)name=Some answer.
Proof.
 intros Parts Ready name;unfold SourceDeferredPromiseLookup.constant.
 destruct(SourceDeferredBase.baseGet hash(SourcePromiseFinePhase.base ds hash parts)name)as[[counter[index pos]]|]eqn:Hit;[|exists None;reflexivity].
 destruct(counter<?SourcePromiseFinePhase.below ds key)eqn:Visible;[|exists None;reflexivity].
 apply Nat.ltb_lt in Visible.
 pose proof(SourcePredictionPast.at_record ds hash parts key name counter index pos Parts Hit Visible)as Bound.
 destruct(Ready index Bound)as[answer Reply];rewrite Reply;cbn[option_map];eexists;reflexivity.
Qed.
Theorem table ds hash parts key states:0<parts->Before key states->forall name,
 exists answer,SourceDeferredPromiseLookup.table hash(SourcePromiseFinePhase.base ds hash parts)states(SourcePromiseFinePhase.below ds key)name=Some answer.
Proof.
 intros Parts Ready name;unfold SourceDeferredPromiseLookup.table.
 destruct(SourceDeferredBase.baseGet hash(SourcePromiseFinePhase.base ds hash parts)name)as[[counter[index pos]]|]eqn:Hit;[|exists None;reflexivity].
 destruct(counter<?SourcePromiseFinePhase.below ds key)eqn:Visible;[|exists None;reflexivity].
 apply Nat.ltb_lt in Visible.
 pose proof(SourcePredictionPast.at_record ds hash parts key name counter index pos Parts Hit Visible)as Bound.
 destruct(Ready index Bound)as[answer Reply];rewrite Reply;cbn[option_map];eexists;reflexivity.
Qed.
Theorem read_prefix bound states:
 (forall key,key<bound->exists cell value,nth_error states key=Some cell /\ SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)->Before bound states.
Proof. intros Ready key Inside;destruct(Ready key Inside)as[cell[value[At Read]]];exists(Some value);unfold SourceDeferredPromiseLookup.slot;rewrite At,Read;reflexivity. Qed.
End SourcePromiseLookupAvailable.
