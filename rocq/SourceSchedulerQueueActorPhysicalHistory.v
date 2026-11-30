(** Simultaneous actor execution projects to the actual raw protocol.
    Tree modify-only discipline and finite mutex support are therefore
    inherited from initialization without separate resource assumptions. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredProjection SourceDeferredConcurrentExecution SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly
 SourceDeferredMutexProjection SourceSchedulerMutexFinite.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPhysicalHistory.
Section Payload.
Context(V:Type).
Theorem history hash base gate ds jobs s out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredConcurrentExecution.Runs(SourceSchedulerQueueActorExecution.raw V s)(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intros Run Valid Quiet;destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs s out Run Valid Quiet)as[After[Ready Physical]].
 exact(SourceSchedulerRawDeferredProjection.history V hash base gate ds jobs _ _ Physical(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)).
Qed.
Theorem initialized hash base gate ds jobs programs out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->SourceDeferredConcurrentExecution.Runs SourceDeferredConcurrentRefs.initial(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intro Run;exact(history hash base gate ds jobs _ out Run(SourceSchedulerQueueActorState.initialized V hash base gate ds jobs programs)(SourceSchedulerQueueActorState.initially_quiet V hash base gate ds jobs programs)).
Qed.
Theorem only hash base gate ds jobs s out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V out).
Proof. intros Run Valid Quiet Only;eapply SourceDeferredTreeModifyOnly.history;[exact(history hash base gate ds jobs s out Run Valid Quiet)|exact Only]. Qed.
Theorem initially_only hash base gate ds jobs programs out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V out).
Proof. intro Run;apply SourceDeferredTreeModifyOnly.initialized;exact(initialized hash base gate ds jobs programs out Run). Qed.
Theorem finite_mutex hash base gate ds jobs programs out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->
 SourceSchedulerMutexFinite.Good(SourceDeferredMutexProjection.mutex(SourceSchedulerQueueActorExecution.raw V out)).
Proof. intro Run;apply SourceDeferredMutexProjection.initialized;exact(initialized hash base gate ds jobs programs out Run). Qed.
End Payload.
End SourceSchedulerQueueActorPhysicalHistory.
Print Assumptions SourceSchedulerQueueActorPhysicalHistory.initially_only.
Print Assumptions SourceSchedulerQueueActorPhysicalHistory.finite_mutex.
