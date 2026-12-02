(** A literal queue command cannot change the publication records.  This
    frame follows from the selected instruction, without a postcondition
    supplied by a caller or an equality of whole-trace endpoints. *)
From ConLeche Require Import SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredTailCaller SourceSchedulerRawRecordTrace
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerRawDeferredState.
Unset Implicit Arguments.
Module SourceSchedulerQueueCommandRecords.
Section Payload.
Context(V:Type).
Theorem command who hash base gate ds jobs before after:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs before after->
 SourceSchedulerRawRecordTrace.records V(SourceSchedulerDeferredCallerState.shared V after)=
 SourceSchedulerRawRecordTrace.records V(SourceSchedulerDeferredCallerState.shared V before).
Proof.
 intro Run;destruct Run as[s out Actual Same|s next raw At Call|s values next raw At Permit Call|
 s next raw At Permit Call|s op next raw At Permit Call|s next mutex At Call|
 s next mutex At Call|s program event out next Call|s kept values next out Idle Own Layout Entry|s next out Idle Own Entry].
 - rewrite Same;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - destruct Call as[s next out Finish|s next out Notify].
   + eapply SourceSchedulerRawRecordTrace.finished;exact Finish.
   + destruct Notify;reflexivity.
 - eapply SourceSchedulerRawRecordTrace.enqueued;exact Entry.
 - eapply SourceSchedulerRawRecordTrace.popped;exact Entry.
Qed.
Theorem selected who hash base gate ds jobs before after:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who before)after->
 SourceSchedulerQueueActorPacketOrigin.records V(SourceSchedulerQueueActorState.select V who before after)=
 SourceSchedulerQueueActorPacketOrigin.records V before.
Proof.
 intro Run;pose proof(command who hash base gate ds jobs _ _ Run)as Frame.
 rewrite SourceSchedulerQueueActorState.shared_caller in Frame;exact Frame.
Qed.
End Payload.
End SourceSchedulerQueueCommandRecords.
Print Assumptions SourceSchedulerQueueCommandRecords.selected.
