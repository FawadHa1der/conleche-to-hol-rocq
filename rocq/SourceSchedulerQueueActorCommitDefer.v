(** The commit path returns its optional ready head to the shared queue.
    None performs no operation; Some executes the literal deferRecord.
    Both derive reusable release/record resources and the cursor frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientExecution SourceDeferredCallerProgram
 SourceSchedulerQueueActorDeferFrame SourceSchedulerPublicationRetained SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorCursorEntry SourceSchedulerRoutedState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCommitDefer.
Section Payload.
Context(V:Type).
Definition Call hash base gate ds jobs who answer s out:=match answer with
 |None=>out=s
 |Some key=>SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs
   (SourceSchedulerQueueActorCallEntry.enter V(SourceSchedulerQueueActorCallEntry.Defer key)who s)out
 end.
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorRecordReady.Ready V who s->
 SourceSchedulerPublicationRetained.Ready V who answer s->exists out,
 Call hash base gate ds jobs who answer s out /\
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorRecordReady.Ready V who out /\ SourceSchedulerPublicationReleaseReady.Ready V who out /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s.
Proof.
 intros Before Records[Counts Actor Phase Buffer Owner];destruct answer as[key|].
 - destruct(SourceSchedulerQueueActorDeferFrame.complete V hash base gate ds jobs s who key Before Actor Phase Owner Buffer)
   as(out & Called & Actual & After & OutActor & OutPhase & Frame & OutOwner).
   destruct Frame as[Scheduler[Empty Receipts]].
   change(SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V s)in Scheduler.
   exists out;split;[exact Called|split;[exact Actual|split;[exact After|split]]].
   + unfold SourceSchedulerQueueActorRecordReady.Ready;rewrite Scheduler;exact Records.
   + split.
     * constructor.
       -- unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite Scheduler;exact Counts.
       -- exists None;exact OutActor.
       -- exact OutPhase.
       -- exact Empty.
       -- exact OutOwner.
     * unfold SourceSchedulerQueueActorCursorEntry.cursor;rewrite Scheduler;reflexivity.
 - exists s;split;[reflexivity|split;[constructor|split;[exact Before|split;[exact Records|split;[|reflexivity]]]]].
   constructor;[exact Counts|exists None;exact Actor|exact Phase|exact Buffer|exact Owner].
Qed.
End Payload.
End SourceSchedulerQueueActorCommitDefer.
Print Assumptions SourceSchedulerQueueActorCommitDefer.complete.
