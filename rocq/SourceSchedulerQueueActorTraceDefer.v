(** Commit transfers the exact retained release head into the queue.
    The None branch is idle. The Some branch executes literal deferRecord,
    and every intermediate scheduler instruction retains the record array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorCommitDefer SourceSchedulerQueueActorDeferFrame
 SourceSchedulerRecordTrace SourceSchedulerQueuePublicationMeasure SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady
 SourceSchedulerPublicationRetained SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseReturn SourceSchedulerGlobalState
 SourceSchedulerQueueActorEnqueueFrames SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTraceDefer.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerPublicationRetained.Ready V who answer s->exists out,
 SourceSchedulerQueueActorCommitDefer.Call V hash base gate ds jobs who answer s out /\
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out /\
 SourceSchedulerPublicationReleaseReady.Ready V who out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V s.
Proof.
 intros Before[Counts Actor Phase Buffer Owner];destruct answer as[key|].
 - destruct(SourceSchedulerQueueActorDeferFrame.complete V hash base gate ds jobs s who key Before Actor Phase Owner Buffer)
   as(out & Called & Actual & After & OutActor & OutPhase & Frame & OutOwner).
   destruct Frame as[Scheduler[Empty Receipts]].
   change(SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V s)in Scheduler.
   assert(Trace:SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out).
   { eapply SourceSchedulerQueuePublicationMeasure.ambient_trace;[exact Actual|exact Before|].
     change(length(SourceSchedulerGlobalState.publications V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=length(SourceSchedulerGlobalState.publications V(SourceSchedulerQueueActorCounterTicks.scheduler V out)));rewrite Scheduler;reflexivity. }
   exists out;split;[exact Called|split;[exact Trace|split]].
   + constructor.
     * unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite Scheduler;exact Counts.
     * exists None;exact OutActor.
     * exact OutPhase.
     * exact Empty.
     * exact OutOwner.
   + split;assumption.
 - exists s;split;[reflexivity|split;[constructor|split]].
   + constructor;[exact Counts|exists None;exact Actor|exact Phase|exact Buffer|exact Owner].
   + split;[exact Actor|reflexivity].
Qed.
End Payload.
End SourceSchedulerQueueActorTraceDefer.
Print Assumptions SourceSchedulerQueueActorTraceDefer.complete.
