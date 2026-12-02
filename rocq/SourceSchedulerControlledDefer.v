(** The commit path returns its optional ready head to the shared queue.
    None performs no operation; Some executes the literal deferRecord.
    Both derive reusable release/record resources and the cursor frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls SourceDeferredCallerProgram
 SourceSchedulerControlledDeferFrame SourceSchedulerPublicationRetained SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorCursorEntry SourceSchedulerRoutedState SourceSchedulerReleaseQueueTrace SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledDefer.
Section Payload.
Context(V:Type).
Definition Call hash base gate ds jobs who answer s out:=match answer with
 |None=>out=s
 |Some key=>SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some key)) /\
   SourceSchedulerQueueActorAmbientCalls.Free V who s /\
   SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs
   (SourceSchedulerQueueActorCallEntry.enter V(SourceSchedulerQueueActorCallEntry.Defer key)who s)out /\
   SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None)
 end.
Theorem actual hash base gate ds jobs who answer s out:
 Call hash base gate ds jobs who answer s out->
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out.
Proof.
 destruct answer as[key|];simpl.
 - intros(At & Free & Run & Returned).
   eapply SourceSchedulerQueueActorAmbientExecution.more.
   + eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free].
   + apply SourceSchedulerQueueActorAmbientExecution.lift.
     exact(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Run).
 - intros E;subst out;constructor.
Qed.
Theorem queue_records who hash base gate ds jobs s out:
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out->
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 eapply SourceSchedulerRecordTrace.primitive_more.
 - exact(SourceSchedulerReleaseQueueTrace.actual_one V who hash base gate ds jobs s mid First).
 - eapply SourceSchedulerReleaseQueueTrace.record_frame.
   eapply SourceSchedulerReleaseQueueTrace.more;[exact First|constructor].
 - exact IH.
Qed.
Theorem records hash base gate ds jobs who answer s out:
 Call hash base gate ds jobs who answer s out->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out.
Proof.
 destruct answer as[key|];simpl.
 - intros(At & Free & Run & Returned).
   eapply SourceSchedulerRecordTrace.ambient_more.
   + eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free].
   + reflexivity.
   + apply SourceSchedulerRecordTrace.lift;exact(queue_records who hash base gate ds jobs _ _ Run).
 - intros E;subst out;constructor.
Qed.
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerPublicationRetained.Ready V who answer s->exists out,
 Call hash base gate ds jobs who answer s out /\
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out /\
 SourceSchedulerPublicationReleaseReady.Ready V who out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V s.
Proof.
 intros Before[Counts Actor Phase Buffer Owner];destruct answer as[key|].
 - destruct(SourceSchedulerControlledDeferFrame.complete V hash base gate ds jobs s who key Before Actor Phase Owner Buffer)
   as(out & Called & Actual & After & OutActor & OutPhase & Frame & OutOwner).
   destruct Frame as[Scheduler[Empty Receipts]].
   change(SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V s)in Scheduler.
   assert(Trace:SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out).
   { apply(records hash base gate ds jobs who(Some key));split;[exact Actor|split;[exact Phase|split;[exact Called|exact OutActor]]]. }
   exists out;split;[split;[exact Actor|split;[exact Phase|split;[exact Called|exact OutActor]]]|split;[exact Trace|split]].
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
End SourceSchedulerControlledDefer.
Print Assumptions SourceSchedulerControlledDefer.actual.
Print Assumptions SourceSchedulerControlledDefer.complete.
