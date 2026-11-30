(** The actual claim/install call preserves the joined worker invariant
    and the local cursor block. Promise eligibility and actual external
    clock replies remain explicit inputs to the computed installer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerReady
 SourceParallelWorkerInstallCall SourceParallelInstallTiming SourceLiveReferenceWrites SourceStats
 SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerWorkerTrace SourceSchedulerWorkerControl
 SourcePromiseProtocol SourceDiagnosticPromiseView SourceWorkerSlotPrefix SourceDiagnosticConstructedInstall.
Unset Implicit Arguments.
Module SourceParallelWorkerInstallReady.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s stop timing liveValues liveBefore ts te previous low high:
 0<parts->nth_error(SourceParallelInstallBody.promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelWorkerReady.Ready ds hash base gate jobs who s stop->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))who=(low,high)->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready who liveBefore->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->
 exists out liveAfter finalStats continuation events,
 SourceParallelWorkerInstallCall.Call mode fuel pins ds hash parts base gate jobs who key s liveBefore timing out liveAfter finalStats continuation events /\
 SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))who=(low,high) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready who liveAfter /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing previous low high(SourceSchedulerWorkerControl.Take key))events
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats finalStats continuation low high SourceSchedulerWorkerControl.Choose).
Proof.
 intros Parts Initial Prefix WorkerReady Block Model LiveReady ClockBefore ClockAfter.
 destruct(SourceParallelWorkerInstallCall.complete mode fuel pins ds hash parts base gate jobs who key s timing liveValues liveBefore ts te previous low high Parts Initial Prefix(proj1 WorkerReady)Model LiveReady ClockBefore ClockAfter)
 as(out & liveAfter & finalStats & continuation & events & Call & Resources & OutModel & OutLiveReady & Cursor & Trace).
 exists out,liveAfter,finalStats,continuation,events;split;[exact Call|split].
 - eapply SourceParallelWorkerReady.cursor_frame;[exact WorkerReady|exact Resources|exact Cursor].
 - split;[rewrite Cursor;exact Block|split;[exact OutModel|split;assumption]].
Qed.
End Program.
End SourceParallelWorkerInstallReady.
Print Assumptions SourceParallelWorkerInstallReady.complete.
