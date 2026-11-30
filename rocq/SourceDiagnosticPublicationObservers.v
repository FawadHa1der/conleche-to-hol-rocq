(** Actual computed publication preserves all available record observers.
    Compute the rich result from the actual promise view, resolve the
    caller's promise, compute goodB against that resolved view, and store
    that exact packet through its existing shared claim ticket. The
    source logical-prefix and fresh-promise conditions remain explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticClaimedPacket SourceDiagnosticPromiseView
 SourceDiagnosticInstallPublication SourceDiagnosticInstallPacket SourceDiagnosticConstructedInstall
 SourceWorkerSlotPrefix SourcePromiseProtocol SourceSchedulerQueueActorPublishObservers
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceInstallPublicationControl
 SourceTypedRefProtocol SourceInstallRecordState SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal SourceDependencyGraph
 SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCursorTicks SourceDiagnosticSharedPublication.
Unset Implicit Arguments.
Module SourceDiagnosticPublicationObservers.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Theorem complete states s who key cell:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublishObservers.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->exists next out deps,
 SourceDiagnosticSharedPublication.Run mode fuel pins ds hash parts base gate jobs states s who key next out deps /\
 SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key=SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\
 SourceSchedulerPublicationReleaseReady.Ready Packet who out /\ SourceSchedulerQueueActorCursorTicks.Stable Packet s out /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready Packet observer s->SourceSchedulerQueueActorRecordReady.Ready Packet observer out).
Proof.
 intros Parts Inside Initial Before Valid Available Release At Ticket.
 destruct(SourceDiagnosticClaimedPacket.complete mode fuel pins ds hash parts states who key Parts Inside Initial Before)
 as(next & Promise & PacketExact & After & OtherPromises).
 destruct(SourceSchedulerQueueActorPublishObservers.complete Packet hash base gate ds jobs s who key cell
 (SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key)Valid Available At Ticket)
 as(out & deps & storedCell & old & Executed & OutValid & OutAvailable & OutAt & Cell & Reply & Spent & Actual & Row & Frame & Cursor & Stable & Observers).
 exists next,out,deps;split.
 - constructor;[exact Promise|exact Executed|exists storedCell;split;[exact OutAt|split;assumption]|exact Row|exact Frame].
 - split;[exact PacketExact|split;[exact After|split;[exact OutValid|split;[exact OutAvailable|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact Release]|split;assumption]]]]].
Qed.
End Program.
End SourceDiagnosticPublicationObservers.
Print Assumptions SourceDiagnosticPublicationObservers.complete.
