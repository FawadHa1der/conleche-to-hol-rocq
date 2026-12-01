(** A worker's returned record bypasses nextReady exactly once. This
    composes the literal Choose step with the actual claim/install call,
    including the failed-claim branch which clears that continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseWorkerExecution.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerReady
 SourcePromiseWorkerInstallCall SourcePromiseWorkerInstallReady SourceParallelInstallTiming SourceLiveReferenceWrites SourceStats
 SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerWorkerTrace SourceSchedulerWorkerControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseWorkerContinuation.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s checked packet stop timing liveValues liveBefore ts te low high:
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
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing(Some key)low high SourceSchedulerWorkerControl.Choose)
 (SourceSchedulerWorkerControl.Selected SourceStats.WStats::events)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats finalStats continuation low high SourceSchedulerWorkerControl.Choose).
Proof.
 intros Worker Ready Block Model LiveReady ClockBefore ClockAfter.
 destruct(SourcePromiseWorkerInstallReady.complete mode fuel pins ds hash parts base gate jobs who key s checked packet stop timing liveValues liveBefore ts te(Some key)low high Worker Ready Block Model LiveReady ClockBefore ClockAfter)
 as(out & liveAfter & finalStats & continuation & events & Call & OutReady & OutBlock & OutModel & OutLiveReady & Trace).
 exists out,liveAfter,finalStats,continuation,events;split;[exact Call|split;[exact OutReady|split;[exact OutBlock|split;[exact OutModel|split;[exact OutLiveReady|]]]]].
 eapply SourceSchedulerWorkerTrace.more;[apply SourceSchedulerWorkerControl.continuation|exact Trace].
Qed.
End Program.
End SourcePromiseWorkerContinuation.
Print Assumptions SourcePromiseWorkerContinuation.complete.
