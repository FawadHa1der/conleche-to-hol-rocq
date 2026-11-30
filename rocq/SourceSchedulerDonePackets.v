(** Exact completed packets persist through every actual shared scheduler step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallDoneArray SourcePromiseProtocol SourceInstallPublicationArray
 SourceSchedulerGlobalSteps SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredFinish SourceSchedulerRawDeferredInterleave
 SourceSchedulerQueueActorPopFrames SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientProjection
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceDependencyGraph.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDonePackets.
Section Payload.
Context(V:Type).
Definition Global key packet s:=SourceInstallDoneArray.Holds V key packet(SourceSchedulerGlobalState.records V s).
Definition Raw key packet s:=Global key packet(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s)).
Definition Holds key packet s:=Raw key packet(SourceSchedulerQueueActorState.shared V s).
Theorem global_step key packet rows n s event receipt out:
 SourceSchedulerGlobalSteps.Step V rows n s event receipt out->Global key packet s->Global key packet out.
Proof.
 intro Run;destruct Run;intro Before;try exact Before.
 eapply SourceInstallDoneArray.history;[eapply SourceInstallPublicationArray.more;[exact H|constructor]|exact Before].
Qed.
Theorem raw_step key packet hash base gate ds jobs s out:
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->Raw key packet s->Raw key packet out.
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
Theorem raw_history key packet hash base gate ds jobs s out:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out->Raw key packet s->Raw key packet out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply raw_step;[exact H|exact Before]]. Qed.
Theorem history key packet hash base gate ds jobs s out:
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->Holds key packet s->Holds key packet out.
Proof.
 intros Run Valid Before;eapply raw_history;[eapply SourceSchedulerQueueActorAmbientProjection.history;[exact Run|exact Valid]|exact Before].
Qed.
End Payload.
End SourceSchedulerDonePackets.
Print Assumptions SourceSchedulerDonePackets.history.
