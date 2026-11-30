(** The worker's tryTake branch is supplied by the actual indexed claim.
    Both outcomes retain nextReady eligibility and source local bounds;
    a true outcome enters installation with a real publication ticket.
    Record-call availability is still an explicit worker invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerControl SourceSchedulerQueueActorTake SourceSchedulerQueueActorRecordReady
 SourceSchedulerNextReadySegment SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCursorTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCursorClaim SourceSchedulerLocalCursor
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceSchedulerQueueActorReleaseEntry.
Unset Implicit Arguments.
Module SourceSchedulerWorkerTake.
Section Payload.
Context(T V:Type).
Theorem complete hash base gate ds jobs who key s stop timing previous low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerQueueActorRecordReady.Ready V who s->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V s)who=(low,high)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who out stop /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V out)who=(low,high) /\
 SourceSchedulerQueueActorTake.Result V who key s out answer /\
 SourceSchedulerWorkerControl.advance T(length ds)(SourceSchedulerWorkerControl.mkState T timing previous low high(SourceSchedulerWorkerControl.Take key))(SourceSchedulerWorkerControl.Taken T answer)=
 Some(SourceSchedulerWorkerControl.mkState T timing(if answer then previous else None)low high(if answer then SourceSchedulerWorkerControl.Install key else SourceSchedulerWorkerControl.Choose)).
Proof.
 intros[Valid Counts CursorReady[oldReply At]Safe Good StopAvailable]Records Free Block Unowned.
 destruct(SourceSchedulerQueueActorTake.complete V hash base gate ds jobs s who key Valid Records)as[out[answer[Run[After[OutRecords[Cursor[Frame Result]]]]]]].
 destruct Frame as[SameCounts[Buffers[Locals[[Raw Tx]Receipts]]]].
 exists out,answer;split;[exact Run|split].
 - constructor.
   + exact After.
   + intros index cell Lookup;apply(Counts index cell);rewrite<-SameCounts;exact Lookup.
   + unfold SourceSchedulerQueueActorCursorClaim.Available,SourceSchedulerQueueActorCursorTicks.reference in *;rewrite Cursor;exact CursorReady.
   + exists oldReply;rewrite Locals;exact At.
   + exact Safe.
   + exact Good.
   + exact StopAvailable.
 - split;[exact OutRecords|split].
   + unfold SourceSchedulerQueueActorAmbientCalls.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex in *;rewrite Raw;exact Free.
   + split.
     * unfold SourceSchedulerQueueActorMutexProtocol.mutex in *;rewrite Raw;exact Unowned.
     * split;[rewrite Cursor;exact Block|split;[exact Result|destruct answer;reflexivity]].
Qed.
End Payload.
End SourceSchedulerWorkerTake.
Print Assumptions SourceSchedulerWorkerTake.complete.
