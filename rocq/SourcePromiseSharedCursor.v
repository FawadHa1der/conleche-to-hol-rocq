(** Executed worker publication also preserves the actual shared cursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerExecution SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceDiagnosticPromiseView
 SourceDiagnosticInstallPacket
 SourceSchedulerQueueActorPublish
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceInstallPublicationControl
 SourceTypedRefProtocol SourceInstallRecordState SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal SourceDependencyGraph SourcePredictionLookup SourcePublishedCommit
 SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCursorTicks.
From ConLeche Require Import Syntax SourcePromiseSharedPublication SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourcePromiseSharedCursor.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Theorem complete states s who key next packet cell:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts states who key next packet->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublish.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->exists out deps,
 SourcePromiseSharedPublication.Run mode fuel pins ds hash parts base gate jobs states s who key next out packet deps /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\
 SourceSchedulerPublicationReleaseReady.Ready Packet who out /\ SourceSchedulerQueueActorCursorEntry.cursor Packet out=SourceSchedulerQueueActorCursorEntry.cursor Packet s.
Proof.
 intros Computed Valid Available Release At Ticket.
 destruct(SourceSchedulerQueueActorPublish.complete Packet hash base gate ds jobs s who key cell
 packet Valid Available At Ticket)
 as(out & deps & storedCell & old & Executed & OutValid & OutAvailable & OutAt & Cell & Reply & Spent & Actual & Row & Frame & Cursor & Stable).
 exists out,deps;split.
 - constructor;[exact Computed|exact Executed|exists storedCell;split;[exact OutAt|split;assumption]|exact Row|exact Frame].
 - split;[exact OutValid|split;[exact OutAvailable|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact Release]|exact Cursor]]].
Qed.
End Program.
End SourcePromiseSharedCursor.
