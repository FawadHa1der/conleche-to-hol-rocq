(** Whole-worker queries, own-promise publication and goodB reads feed
    the actual shared record store and activate its dependency-release
    frame. No canonical resolved-prefix equality is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerExecution SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceDiagnosticPromiseView
 SourceDiagnosticInstallPacket
 SourceSchedulerQueueActorPublish
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceInstallPublicationControl
 SourceTypedRefProtocol SourceInstallRecordState SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal SourceDependencyGraph SourcePredictionLookup SourcePublishedCommit
 SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorCursorTicks.
Unset Implicit Arguments.
Module SourcePromiseSharedPublication.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Record Run states s who key next out packet deps:Prop:=run{
 computation:SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts states who key next packet;
 executed:SourceSchedulerQueueActorAmbientExecution.Runs Packet hash base gate ds jobs s out;
 stored:exists cell,nth_error(SourceSchedulerQueueActorPublish.records Packet out)key=Some cell /\
   SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference Packet cell)=Some(SourceInstallRecordState.Done Packet packet) /\
   SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Spent;
 dependencies:nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps;
 frame:nth_error(SourceSchedulerGlobalState.frames Packet(SourceSchedulerQueueActorCounterTicks.scheduler Packet out))key=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)}.
Theorem complete states s who key next packet cell:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts states who key next packet->
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready Packet who s->
 SourceSchedulerPublicationReleaseReady.Ready Packet who s->nth_error(SourceSchedulerQueueActorPublish.records Packet s)key=Some cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->exists out deps,
 Run states s who key next out packet deps /\
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready Packet who out /\
 SourceSchedulerPublicationReleaseReady.Ready Packet who out.
Proof.
 intros Computed Valid Available Release At Ticket.
 destruct(SourceSchedulerQueueActorPublish.complete Packet hash base gate ds jobs s who key cell
 packet Valid Available At Ticket)
 as(out & deps & storedCell & old & Executed & OutValid & OutAvailable & OutAt & Cell & Reply & Spent & Actual & Row & Frame & Cursor & Stable).
 exists out,deps;split.
 - constructor;[exact Computed|exact Executed|exists storedCell;split;[exact OutAt|split;assumption]|exact Row|exact Frame].
 - split;[exact OutValid|split;[exact OutAvailable|eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact Release]]].
Qed.
Theorem exact states s who key next out packet deps final:0<parts->Run states s who key next out packet deps->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot next final->
 packet=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Run Later;eapply SourcePromiseWorkerExecution.stable;
 [exact Parts|exact(computation states s who key next out packet deps Run)|exact Later].
Qed.
End Program.
End SourcePromiseSharedPublication.
