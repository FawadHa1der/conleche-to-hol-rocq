(** Queue commands and physical queue-reference ticks do not change the
    dependency scheduler. The complete global-state frame follows from
    the actual selected instructions, including setup and completion. *)
From ConLeche Require Import SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredTailCaller SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredFinish SourceSchedulerRoutedState
 SourceSchedulerRoutedQueue SourceDeferredTransactionRouting SourceDeferredRefCalls
 SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceSchedulerReleaseQueueTrace
 SourceSchedulerControlledLockedRead SourceSchedulerControlledPop.
Unset Implicit Arguments.
Module SourceSchedulerQueueGlobalFrame.
Section Payload.
Context(V:Type).
Definition global s:=SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s).
Definition scheduler s:=global(SourceSchedulerQueueActorState.shared V s).
Theorem enqueued s who kept values out:
 SourceSchedulerRawDeferredEntry.enqueue V who kept values s=Some out->global out=global s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue,SourceDeferredTransactionRouting.enqueue.
 destruct(SourceDeferredRefCalls.enqueue who values(SourceSchedulerRoutedState.refs V(SourceSchedulerRawDeferredState.routing V s)));[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem popped s who out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->global out=global s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop,SourceSchedulerRoutedQueue.pop.
 destruct(SourceDeferredRefCalls.pop who(SourceSchedulerRoutedState.refs V(SourceSchedulerRawDeferredState.routing V s)))as[[refs answer]|];[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem finished s who out:SourceSchedulerRawDeferredFinish.finish V who s=Some out->global out=global s.
Proof.
 unfold SourceSchedulerRawDeferredFinish.finish;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)));[|discriminate].
 intro Call;injection Call as Equal;subst out;reflexivity.
Qed.
Theorem command who hash base gate ds jobs before after:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs before after->
 global(SourceSchedulerDeferredCallerState.shared V after)=global(SourceSchedulerDeferredCallerState.shared V before).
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
   + eapply finished;exact Finish.
   + destruct Notify;reflexivity.
 - eapply enqueued;exact Entry.
 - eapply popped;exact Entry.
Qed.
Theorem selected who hash base gate ds jobs before after:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who before)after->
 scheduler(SourceSchedulerQueueActorState.select V who before after)=scheduler before.
Proof.
 intro Run;pose proof(command who hash base gate ds jobs _ _ Run)as Frame.
 rewrite SourceSchedulerQueueActorState.shared_caller in Frame;exact Frame.
Qed.
Theorem step who hash base gate ds jobs before after:
 SourceSchedulerReleaseQueueTrace.Step V who hash base gate ds jobs before after->scheduler after=scheduler before.
Proof. intro Run;destruct Run;[eapply selected;exact H|reflexivity|reflexivity]. Qed.
Theorem history who hash base gate ds jobs before after:
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs before after->scheduler after=scheduler before.
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun;eapply step;exact H].
Qed.
Theorem read hash base gate ds jobs who before after value:
 SourceSchedulerControlledLockedRead.Call V hash base gate ds jobs who before after value->scheduler after=scheduler before.
Proof. intros[previous[At[Body Returned]]];exact(history who hash base gate ds jobs _ _ Body). Qed.
Theorem pop hash base gate ds jobs who before after value:
 SourceSchedulerControlledPop.Call V hash base gate ds jobs who before after value->scheduler after=scheduler before.
Proof. intros[previous[At[Free[Body Returned]]]];exact(history who hash base gate ds jobs _ _ Body). Qed.
End Payload.
End SourceSchedulerQueueGlobalFrame.
Print Assumptions SourceSchedulerQueueGlobalFrame.history.
Print Assumptions SourceSchedulerQueueGlobalFrame.read.
