(** A real tryTake precedes the concrete timed installer. Successful
    claims supply the actual stored ticket and derive the record bound;
    both outcomes preserve every installer resource and local cursor. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceSchedulerQueueActorTake
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorPublish SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorState
 SourceInstallPublicationControl SourceSchedulerRecordBounds SourceSchedulerWorkerControl SourceStats.
Unset Implicit Arguments.
Module SourceParallelInstallClaim.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s timing previous low high:SourceParallelInstallBody.Resources ds hash base gate jobs who s->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\ SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\ SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerQueueActorTake.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)answer /\
 (answer=true->key<length ds /\ exists cell,nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))key=Some cell /\ SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who) /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerWorkerControl.advance SourceStats.WStats(length ds)(SourceSchedulerWorkerControl.mkState SourceStats.WStats timing previous low high(SourceSchedulerWorkerControl.Take key))(SourceSchedulerWorkerControl.Taken SourceStats.WStats answer)=
 Some(SourceSchedulerWorkerControl.mkState SourceStats.WStats timing(if answer then previous else None)low high(if answer then SourceSchedulerWorkerControl.Install key else SourceSchedulerWorkerControl.Choose)).
Proof.
 intros[Valid[RecordReady[ReleaseReady Rest]]].
 destruct(SourceSchedulerQueueActorTake.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who key Valid RecordReady)
 as(shared & answer & Run & After & OutRecords & Cursor & Frame & Result).
 set(out:=SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)).
 exists out,answer;split;[exact Run|split].
 - split;[exact After|split;[exact OutRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Frame|exact ReleaseReady]|exact Rest]]].
 - split;[reflexivity|].
   split;[reflexivity|].
   split;[reflexivity|].
   split;[exact Result|].
   split.
   + intro True;subst answer;unfold SourceSchedulerQueueActorTake.Result in Result.
     destruct(nth_error(SourceSchedulerQueueActorTake.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key)as[before|]eqn:Lookup.
     * destruct Result as(cell & prefix & actual & Actual & Value & At & Reply & Ticket).
       split;[eapply SourceSchedulerRecordBounds.selected;[exact(proj1 After)|exact At]|exists cell;split;assumption].
     * destruct Result as[Impossible Equal];discriminate.
   + split;[exact Cursor|destruct answer;reflexivity].
Qed.
End Program.
End SourceParallelInstallClaim.
Print Assumptions SourceParallelInstallClaim.complete.
