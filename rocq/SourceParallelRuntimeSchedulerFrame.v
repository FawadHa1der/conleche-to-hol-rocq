(** Queue pops and stop reads preserve the dependency scheduler. These
    concrete frames transport the entry conditions of the cursor branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelCallerMachine SourcePromiseCallerPhysical
 SourceParallelInstallBody SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerCursorRecordEntry
 SourceSchedulerCursorRecordTicks SourceSchedulerLocalCursor SourceParallelRuntimeControlledStopRead.
Unset Implicit Arguments.
Module SourceParallelRuntimeSchedulerFrame.
Section Result.
Context(T:Type).
Definition scheduler s:=SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T s)).
Definition Frame before after:=scheduler after=scheduler before.
Theorem trans before middle after:Frame before middle->Frame middle after->Frame before after.
Proof. unfold Frame;intros First Last;rewrite Last;exact First. Qed.
Theorem ready owner before after:Frame before after->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)).
Proof.
 intros Same Ready key cell At;apply Ready with(key:=key).
 change(nth_error(SourceSchedulerGlobalState.counts SourceParallelInstallBody.Packet(scheduler after))key=Some cell)in At.
 unfold Frame in Same;rewrite Same in At;exact At.
Qed.
Theorem cursor before after:Frame before after->
 SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))=
 SourceSchedulerCursorRecordEntry.cursor SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)).
Proof.
 intro Same;change(SourceSchedulerGlobalState.cursor SourceParallelInstallBody.Packet(scheduler after)=
 SourceSchedulerGlobalState.cursor SourceParallelInstallBody.Packet(scheduler before)).
 unfold Frame in Same;rewrite Same;reflexivity.
Qed.
Theorem reference before after:Frame before after->
 SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))=
 SourceSchedulerCursorRecordTicks.reference SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before)).
Proof.
 intro Same;change(SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor SourceParallelInstallBody.Packet(scheduler after))=
 SourceSchedulerLocalCursor.reference(SourceSchedulerGlobalState.cursor SourceParallelInstallBody.Packet(scheduler before))).
 unfold Frame in Same;rewrite Same;reflexivity.
Qed.
Theorem stop owner before after value:SourceParallelRuntimeControlledStopRead.Call T owner before after value->Frame before after.
Proof.
 intro Read;unfold Frame,scheduler;rewrite(SourceParallelRuntimeControlledStopRead.caller T owner before after value Read);reflexivity.
Qed.
End Result.
End SourceParallelRuntimeSchedulerFrame.
Print Assumptions SourceParallelRuntimeSchedulerFrame.ready.
Print Assumptions SourceParallelRuntimeSchedulerFrame.reference.
