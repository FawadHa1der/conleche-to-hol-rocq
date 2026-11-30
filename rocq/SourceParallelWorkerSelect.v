(** nextReady preserves the worker invariant at every nonsleeping
    endpoint. The stop reference and local block come from the actual
    execution, rather than fresh assumptions for the following call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerReady
 SourceParallelNextReadyCall SourceSchedulerNextReadySegment SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor
 SourceSchedulerWorkerTrace SourceSchedulerWorkerControl SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerSelect.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who s stop timing low high:
 SourceParallelWorkerReady.Ready ds hash base gate jobs who s stop->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))who=(low,high)->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment SourceParallelInstallBody.Packet hash base gate ds jobs who(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)stop stopOut(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)choice control events /\
 SourceSchedulerNextReadySegment.Endpoint SourceParallelInstallBody.Packet who choice(SourceParallelInstallBody.scheduler out) /\
 (SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out)->SourceParallelWorkerReady.Ready ds hash base gate jobs who out stopOut) /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))who=(SourceSchedulerNextReadyControl.lo choice,SourceSchedulerNextReadyControl.hi choice) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing None low high SourceSchedulerWorkerControl.Choose)
 (SourceSchedulerWorkerControl.Selected SourceStats.WStats::map(SourceSchedulerWorkerControl.ReadyEvent SourceStats.WStats)control)
 (SourceSchedulerWorkerControl.after_ready SourceStats.WStats timing choice).
Proof.
 intros[Resources[Cursor[Safe[Good Available]]]]Block.
 destruct(SourceParallelNextReadyCall.complete ds hash base gate jobs who s stop timing low high Resources Cursor Safe Good Available Block)
 as(out & stopOut & choice & control & events & Segment & Endpoint & Records & Empty & Restored & Promises & Waiting & Mutex & Trace).
 pose proof Segment as Details;destruct Details as[SharedRun StopRun Eligible Owner OutBlock SourceRun Buffers].
 destruct Eligible as[Valid Counts OutCursor Actor OutSafe OutGood OutAvailable].
 exists out,stopOut,choice,control,events;split;[exact Segment|split;[exact Endpoint|split]].
 - intro Free;split;[apply Restored;exact Free|split;[exact OutCursor|split;[exact OutSafe|split;assumption]]].
 - split;[exact OutBlock|split;[exact Promises|split;[exact Waiting|split;assumption]]].
Qed.
Theorem returned_ready who out stop choice answer:
 SourceSchedulerNextReadySegment.Endpoint SourceParallelInstallBody.Packet who choice(SourceParallelInstallBody.scheduler out)->
 SourceSchedulerNextReadyControl.phase choice=SourceSchedulerNextReadyControl.Returned answer->
 (SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out)->SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop)->
 SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop.
Proof. intros Endpoint Phase Restore;apply Restore;unfold SourceSchedulerNextReadySegment.Endpoint in Endpoint;rewrite Phase in Endpoint;exact Endpoint. Qed.
Theorem retry_ready who out stop choice:
 SourceSchedulerNextReadySegment.Endpoint SourceParallelInstallBody.Packet who choice(SourceParallelInstallBody.scheduler out)->
 SourceSchedulerNextReadyControl.phase choice=SourceSchedulerNextReadyControl.Stop->
 (SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out)->SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop)->
 SourceParallelWorkerReady.Ready ds hash base gate jobs who out stop.
Proof. intros Endpoint Phase Restore;apply Restore;unfold SourceSchedulerNextReadySegment.Endpoint in Endpoint;rewrite Phase in Endpoint;exact Endpoint. Qed.
End Program.
End SourceParallelWorkerSelect.
Print Assumptions SourceParallelWorkerSelect.complete.
