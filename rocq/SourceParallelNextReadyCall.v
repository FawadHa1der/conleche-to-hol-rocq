(** nextReady at the actual worker Choose boundary. It derives the
    scheduler prerequisites from the preceding install's resources,
    retains the record array and empty buffer, and embeds the literal
    nextReady trace into the worker control. Sleeping endpoints remain
    explicit; no unconditional completion or fairness is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceSchedulerNextReadyRecordIteration
 SourceSchedulerNextReadySegment SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorCursorClaim SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol SourceSchedulerLocalCursor
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerRoutedState SourceSchedulerGlobalState
 SourceSchedulerWorkerControl SourceSchedulerWorkerTrace SourceSchedulerNextReadyControl SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelNextReadyCall.
Definition rebase s shared:=SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s).
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who s stop timing low high:
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 SourceSchedulerQueueActorCursorClaim.Available SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerStopReference.Safe stop->(exists value,SourceTypedRefProtocol.Good value stop)->SourceSchedulerStopProgress.Available who stop->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))who=(low,high)->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment SourceParallelInstallBody.Packet hash base gate ds jobs who(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)stop stopOut(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)choice control events /\
 SourceSchedulerNextReadySegment.Endpoint SourceParallelInstallBody.Packet who choice(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerRoutedState.buffers SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.routing SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))who=[] /\
 (SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out)->SourceParallelInstallBody.Resources ds hash base gate jobs who out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\ SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\ SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing None low high SourceSchedulerWorkerControl.Choose)
 (SourceSchedulerWorkerControl.Selected SourceStats.WStats::map(SourceSchedulerWorkerControl.ReadyEvent SourceStats.WStats)control)
 (SourceSchedulerWorkerControl.after_ready SourceStats.WStats timing choice).
Proof.
 intros[Valid[Records[[Counts Actor Phase Empty Owner]Rest]]]CursorReady Safe Good StopReady Block.
 assert(Before:SourceSchedulerNextReadySegment.Eligible SourceParallelInstallBody.Packet hash base gate ds jobs who(SourceParallelInstallBody.scheduler s)stop)by(constructor;assumption).
 destruct(SourceSchedulerNextReadyRecordIteration.complete SourceParallelInstallBody.Packet hash base gate ds jobs who(SourceParallelInstallBody.scheduler s)stop low high Before Phase Block Owner)
 as(shared & stopOut & choice & control & events & Segment & Endpoint & RecordFrame).
 set(out:=rebase s shared).
 pose proof Segment as Details;destruct Details as[SharedRun StopRun OutEligible OutOwner OutBlock SourceControl Buffers].
 assert(OutRecords:SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet who shared).
 { unfold SourceSchedulerQueueActorRecordReady.Ready.
   change(SourceSchedulerGlobalState.records SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet shared)=SourceSchedulerGlobalState.records SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)))in RecordFrame.
   rewrite RecordFrame;exact Records. }
 assert(OutEmpty:SourceSchedulerRoutedState.buffers SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.routing SourceParallelInstallBody.Packet shared)who=[]).
 { rewrite Buffers;exact Empty. }
 exists out,stopOut,choice,control,events;split;[exact Segment|split;[exact Endpoint|split;[exact OutRecords|split;[exact OutEmpty|split]]]].
 - intro Free;destruct OutEligible as[OutValid OutCounts OutCursor OutActor OutSafe OutGood OutStop].
   split;[exact OutValid|split;[exact OutRecords|split;[|exact Rest]]].
   constructor;[exact OutCounts|exact OutActor|exact Free|exact OutEmpty|exact OutOwner].
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
   apply SourceSchedulerWorkerTrace.start;exact SourceControl.
Qed.
End Program.
End SourceParallelNextReadyCall.
Print Assumptions SourceParallelNextReadyCall.complete.
