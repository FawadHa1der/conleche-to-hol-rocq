(** The actual computed no-mark installer at installTimed's call site.
    Real clock replies and live reference writes wrap the exact packet and
    continuation. Worker statistics and the subsequent Choose control are
    computed, and installer resources are carried to the next call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallTiming
 SourceLiveReferenceWrites SourcePoolLive SourceStats SourceSchedulerWorkerControl SourceSchedulerWorkerTrace
 SourceDiagnosticInstallPublication SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix SourceDiagnosticPromiseView
 SourcePromiseProtocol SourceSchedulerQueueActorPublish SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelComputedInstallTimed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s cell timing liveValues liveBefore ts te previous low high:
 0<parts->key<length ds->
 nth_error(SourceParallelInstallBody.promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready who liveBefore->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->exists out liveAfter continuation,
 SourceParallelInstallTiming.Runs SourceParallelInstallBody.State SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)who key
 (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet s liveBefore timing(SourceParallelInstallTiming.Start SourceParallelInstallBody.Packet))
 [SourceParallelInstallTiming.ClockRead ts;SourceParallelInstallTiming.LiveBegin;SourceParallelInstallTiming.InstallBody;SourceParallelInstallTiming.ClockRead te;SourceParallelInstallTiming.LiveIdle]
 (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet out liveAfter(SourceStats.add timing key ts te)
 (SourceParallelInstallTiming.Done SourceParallelInstallBody.Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation)) /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises out))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 SourceLiveReferenceWrites.Model(SourceParallelInstallTiming.ended_values(SourceParallelInstallTiming.enabled liveBefore)who
 (SourceParallelInstallTiming.begun_values(SourceParallelInstallTiming.enabled liveBefore)who key ts liveValues))liveAfter /\ SourceLiveReferenceWrites.Ready who liveAfter /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing previous low high(SourceSchedulerWorkerControl.Install key))
 [SourceSchedulerWorkerControl.Installed SourceStats.WStats continuation(SourceStats.add timing key ts te)]
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats(SourceStats.add timing key ts te)continuation low high SourceSchedulerWorkerControl.Choose).
Proof.
 intros Parts Inside Initial Prefix Resources At Ticket Model Ready BeforeClock AfterClock.
 destruct(SourceParallelInstallBody.complete mode fuel pins ds hash parts base gate jobs who key s cell Parts Inside Initial Prefix Resources At Ticket)
 as(out & continuation & Body & After & NewPrefix).
 destruct(SourceParallelInstallTiming.complete SourceParallelInstallBody.State SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)who key s out _ continuation timing liveValues liveBefore ts te Body Model Ready BeforeClock AfterClock)
 as(liveAfter & Timed & LiveAfter & LiveReady).
 exists out,liveAfter,continuation;split;[exact Timed|split;[exact After|split;[exact NewPrefix|split;[exact LiveAfter|split;[exact LiveReady|]]]]].
 eapply SourceSchedulerWorkerTrace.more;[apply SourceSchedulerWorkerControl.installed|constructor].
Qed.
End Program.
End SourceParallelComputedInstallTimed.
Print Assumptions SourceParallelComputedInstallTimed.complete.
