(** An idle mutex instruction retains its actual operation, selected
    caller, guard and primitive result. Its record frame and common
    scheduler execution follow from that concrete instruction. *)
From ConLeche Require Import SourceSchedulerIdleMutexActions SourceSchedulerQueueActorIdleMutex
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerRawDeferredState SourceSchedulerRecordTrace SourceSchedulerQueueActorPopFrames
 SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerControlledIdleMutex.
Section Payload.
Context(V:Type).
Definition Call operation who before after:=exists answer mutex,
 SourceSchedulerQueueActorState.actors V before who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerIdleMutexActions.Allowed operation(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V before)) /\
 SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V before))=Some mutex /\
 after=SourceSchedulerQueueActorIdleMutex.apply_mutex V before mutex.
Theorem actual hash base gate ds jobs operation who before after:Call operation who before after->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs before after.
Proof.
 intros[answer[mutex[At[Allowed[Run After]]]]];subst after.
 eapply SourceSchedulerRecordTrace.ambient_more.
 - eapply SourceSchedulerQueueActorAmbientExecution.idle;[exact At|exact Allowed|exact Run].
 - reflexivity.
 - constructor.
Qed.
Theorem frame operation who before after:Call operation who before after->
 SourceSchedulerQueueActorPopFrames.Frame V before after /\
 (forall observer,SourceSchedulerQueueActorState.actors V after observer=SourceSchedulerQueueActorState.actors V before observer).
Proof.
 intros[answer[mutex[At[Allowed[Run After]]]]];subst after;split.
 - apply SourceSchedulerQueueActorPopFrames.routing;reflexivity.
 - intro;reflexivity.
Qed.
End Payload.
End SourceSchedulerControlledIdleMutex.
Print Assumptions SourceSchedulerControlledIdleMutex.actual.
Print Assumptions SourceSchedulerControlledIdleMutex.frame.
