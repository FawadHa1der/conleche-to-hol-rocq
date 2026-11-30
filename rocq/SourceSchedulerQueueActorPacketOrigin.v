(** Every completed packet or retained completed read reply in the actual
    initialized shared scheduler originates in its indexed publication
    ledger. In particular, a successful actual peekDone has that origin. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady SourceDependencyGraph
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPeek SourceInstallPublicationArray
 SourceInstallPublicationControl SourceInstallRecordState SourceInstallArrayPacketOrigin SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPacketOrigin.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Definition events s:=SourceSchedulerGlobalState.publications V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Theorem history hash base gate ds jobs s:SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceInstallPublicationArray.Runs V(SourceInstallPublicationArray.initial V(length(SourceDependencyGraph.run hash base gate ds jobs)))(events s)(records s).
Proof.
 intro Valid;pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 exact(proj1(proj1 Global)).
Qed.
Theorem replied hash base gate ds jobs s key cell packet observer:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->nth_error(records s)key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)observer=SourceTypedRefProtocol.Returned(inl(SourceInstallRecordState.Done V packet))->
 exists who old,In(key,SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V packet))(events s).
Proof.
 intros Valid At Reply;eapply SourceInstallArrayPacketOrigin.replied;[exact(history hash base gate ds jobs s Valid)|exact At|exact Reply].
Qed.
Theorem peek hash base gate ds jobs s out who key packet:
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out->SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorPeek.Result V who key s out(Some packet)->
 exists publisher old,In(key,SourceTypedRefProtocol.Swapped publisher old(SourceInstallRecordState.Done V packet))(events out).
Proof.
 intros Run Valid Read;unfold SourceSchedulerQueueActorPeek.Result in Read.
 destruct(nth_error(SourceSchedulerQueueActorPeek.records V s)key)as[before|];[|destruct Read as[Impossible Same];discriminate].
 destruct Read as(after & ticks & value & Get & Trace & Answer & Lookup & Reply).
 destruct value as[| |observed];cbn[SourceInstallRecordState.peek]in Answer;try discriminate.
 injection Answer as Equal;subst observed.
 eapply replied;[exact(proj1(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s out Run Valid))|exact Lookup|exact Reply].
Qed.
End Payload.
End SourceSchedulerQueueActorPacketOrigin.
Print Assumptions SourceSchedulerQueueActorPacketOrigin.peek.
