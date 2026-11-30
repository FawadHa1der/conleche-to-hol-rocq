(** A true tryTake derives its own unresolved promise from the shared
    invariant. False claims and already-done reads require no fresh
    promise. The claim's origin is proved from actual record history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerClaimPromises SourcePromiseClaimInvariant SourcePromiseProtocol
 SourceSchedulerQueueActorTake SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorState
 SourceInstallClaimOrigin SourceInstallPublicationControl.
Unset Implicit Arguments.
Module SourceSchedulerClaimFreshPromise.
Section Payload.
Context(A V:Type).
Theorem successful states hash base gate ds jobs who key s out:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceSchedulerClaimPromises.Holds A V states s->SourceSchedulerQueueActorTake.Result V who key s out true->
 nth_error states key=Some(SourcePromiseProtocol.initial A).
Proof.
 intros Valid Promises;unfold SourceSchedulerQueueActorTake.Result.
 destruct(nth_error(SourceSchedulerQueueActorTake.records V s)key)as[before|]eqn:At.
 - intros(after & prefix & actual & Run & Answer & Last & Reply & Ticket).
   apply(Promises key before At).
   eapply SourceInstallClaimOrigin.successful.
   + eapply SourceSchedulerQueueActorRecordReady.valid_at;[exact Valid|exact At].
   + rewrite<-Answer in Run;exact Run.
 - intros[Impossible Equal];discriminate.
Qed.
End Payload.
End SourceSchedulerClaimFreshPromise.
Print Assumptions SourceSchedulerClaimFreshPromise.successful.
