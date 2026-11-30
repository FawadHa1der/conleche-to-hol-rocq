(** The fresh-promise invariant follows every actual shared scheduler
    step. Queue routing, cursor/counter operations and mutex effects do
    not create unclaimed records; publication control is monotone. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseClaimInvariant SourcePromiseProtocol SourceInstallPublicationArray
 SourceSchedulerGlobalSteps SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredFinish SourceSchedulerRawDeferredInterleave
 SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientProjection
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceDependencyGraph.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerClaimPromises.
Section Payload.
Context(A V:Type).
Definition Global states s:=SourcePromiseClaimInvariant.Holds A V states(SourceSchedulerGlobalState.records V s).
Definition Raw states s:=Global states(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s)).
Definition Holds states s:=Raw states(SourceSchedulerQueueActorState.shared V s).
Theorem global_step states rows n s event receipt out:
 SourceSchedulerGlobalSteps.Step V rows n s event receipt out->Global states s->Global states out.
Proof.
 intro Run;destruct Run;intro Before;try exact Before.
 eapply SourcePromiseClaimInvariant.record_history;[exact Before|eapply SourceInstallPublicationArray.more;[exact H|constructor]].
Qed.
Theorem raw_step states hash base gate ds jobs s out:
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->Raw states s->Raw states out.
Proof.
 intro Run;destruct Run as[s event receipt out destination One|s who|s who kept records out Idle Own Layout Call|s who out Idle Own Call|s next Body|s who tx out Busy Call];intro Before.
 - eapply global_step;[exact One|exact Before].
 - exact Before.
 - unfold Raw;rewrite(proj1(SourceSchedulerQueueActorEnqueueFrames.entry V who kept records s out Call));exact Before.
 - unfold Raw;rewrite(proj1(SourceSchedulerQueueActorPopFrames.entry V who s out Call));exact Before.
 - exact Before.
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)));[|discriminate].
   injection Call as Equal;subst out;exact Before.
Qed.
Theorem raw_history states hash base gate ds jobs s out:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out->Raw states s->Raw states out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply raw_step;[exact H|exact Before]]. Qed.
Theorem history states hash base gate ds jobs s out:
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->Holds states s->Holds states out.
Proof.
 intros Run Valid Before;eapply raw_history;[eapply SourceSchedulerQueueActorAmbientProjection.history;[exact Run|exact Valid]|exact Before].
Qed.
Theorem initial hash base gate ds jobs programs:
 Holds(repeat(SourcePromiseProtocol.initial A)(length ds))(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs).
Proof.
 change(SourcePromiseClaimInvariant.Holds A V(repeat(SourcePromiseProtocol.initial A)(length ds))(SourceInstallPublicationArray.initial V(length(SourceDependencyGraph.run hash base gate ds jobs)))).
 rewrite SourceDependencyGraph.size;apply SourcePromiseClaimInvariant.initial.
Qed.
End Payload.
End SourceSchedulerClaimPromises.
Print Assumptions SourceSchedulerClaimPromises.history.
