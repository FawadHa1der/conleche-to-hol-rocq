(** Record-array bounds follow from initialized scheduler history, even
    after arbitrary actual claims/publications; no fresh-array premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady
 SourceInstallPublicationArray SourceDependencyGraph.
Unset Implicit Arguments.
Module SourceSchedulerRecordBounds.
Section Payload.
Context(V:Type).
Theorem size hash base gate ds jobs s:SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 length(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=length ds.
Proof.
 intro Valid;pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 pose proof(SourceInstallPublicationArray.length_preserved V _ _ _(proj1(proj1 Global)))as Size.
 unfold SourceInstallPublicationArray.initial in Size;rewrite repeat_length,SourceDependencyGraph.size in Size;exact Size.
Qed.
Theorem selected hash base gate ds jobs s key cell:SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 nth_error(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->key<length ds.
Proof.
 intros Valid At;rewrite<-(size hash base gate ds jobs s Valid);apply nth_error_Some;rewrite At;discriminate.
Qed.
End Payload.
End SourceSchedulerRecordBounds.
Print Assumptions SourceSchedulerRecordBounds.size.
