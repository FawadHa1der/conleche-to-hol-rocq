(** The actual claim/install call preserves the joined worker invariant
    and the local cursor block. Promise eligibility and actual external
    clock replies remain explicit inputs to the computed installer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseWorkerExecution.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerReady
 SourcePromiseWorkerInstallCall SourceParallelInstallTiming SourceLiveReferenceWrites SourceStats
 SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerWorkerTrace SourceSchedulerWorkerControl.
Unset Implicit Arguments.
Module SourcePromiseWorkerInstallReady.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s checked packet stop timing liveValues liveBefore ts te previous low high:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts(SourceParallelInstallBody.promises s)who key checked packet->
 SourceParallelWorkerReady.Ready ds hash base gate jobs who s stop->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))who=(low,high)->
 SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready who liveBefore->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->
 exists out liveAfter finalStats continuation events,
 SourcePromiseWorkerInstallCall.Call mode fuel pins ds hash parts base gate jobs who key packet s liveBefore timing out liveAfter finalStats continuation events /\
 SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))who=(low,high) /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready who liveAfter /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing previous low high(SourceSchedulerWorkerControl.Take key))events
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats finalStats continuation low high SourceSchedulerWorkerControl.Choose).
Proof.
 intros Worker WorkerReady Block Model LiveReady ClockBefore ClockAfter.
 destruct(SourcePromiseWorkerInstallCall.complete mode fuel pins ds hash parts base gate jobs who key s checked packet timing liveValues liveBefore ts te previous low high Worker(proj1 WorkerReady)Model LiveReady ClockBefore ClockAfter)
 as(out & liveAfter & finalStats & continuation & events & Call & Resources & OutModel & OutLiveReady & Cursor & Trace).
 exists out,liveAfter,finalStats,continuation,events;split;[exact Call|split].
 - eapply SourceParallelWorkerReady.cursor_frame;[exact WorkerReady|exact Resources|exact Cursor].
 - split;[rewrite Cursor;exact Block|split;[exact OutModel|split;assumption]].
Qed.
End Program.
End SourcePromiseWorkerInstallReady.
Print Assumptions SourcePromiseWorkerInstallReady.complete.
