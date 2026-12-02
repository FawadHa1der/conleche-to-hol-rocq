(** A locked deferred-count call retains the actual selected read commands
    and reference ticks. Its body starts at the explicit read-entry control;
    admitting that pure entry in the common runtime remains separate. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorIdleRead SourceSchedulerQueueSelectedRead
 SourceSchedulerReleaseQueueTrace SourceSchedulerControlledPop SourceSchedulerRecordTrace
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorActiveProtocol SourceSchedulerQueueActorCallerProtocol
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorTailProgress
 SourceSchedulerReadFramedProgress SourceSchedulerRawDeferredExecution SourceDeferredCallerProgram
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourceSchedulerControlledLockedRead.
Section Payload.
Context(V:Type).
Definition enter:=SourceSchedulerQueueActorIdleRead.enter V.
Definition Call hash base gate ds jobs who before after value:=exists previous,
 SourceSchedulerQueueActorState.actors V before who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous) /\
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs(enter who before)after /\
 SourceSchedulerQueueActorState.actors V after who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some value)).
Theorem actual_body hash base gate ds jobs who before after value:Call hash base gate ds jobs who before after value->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs(enter who before)after.
Proof. intros[previous[At[Body Returned]]];eapply SourceSchedulerControlledPop.selected_records;exact Body. Qed.
Theorem selected_others hash base gate ds jobs who before after:
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs before after->
 forall observer,observer<>who->SourceSchedulerQueueActorState.actors V after observer=SourceSchedulerQueueActorState.actors V before observer.
Proof.
 intro Run;induction Run as[s|s middle out First Rest IH];intros observer Different;[reflexivity|].
 rewrite(IH observer Different);destruct First;try reflexivity.
 apply SourceSchedulerQueueActorPaths.other;exact Different.
Qed.
Theorem preserved hash base gate ds jobs who before after value:Call hash base gate ds jobs who before after value->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs after.
Proof.
 intros[previous[At[Selected OutAt]]][Good[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorIdleRead.valid V who before hash base gate ds jobs Good)as EnterValid.
 pose proof(SourceSchedulerQueueActorIdleRead.quiet V who before previous At Quiet)as EnterQuiet.
 pose proof(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Selected)as Run.
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs _ _ Run EnterValid EnterQuiet)as[After[AfterQuiet Physical]].
 assert(OtherActors:forall observer,observer<>who->SourceSchedulerQueueActorState.actors V after observer=SourceSchedulerQueueActorState.actors V before observer).
 { intros observer Different;rewrite(selected_others hash base gate ds jobs who _ _ Selected observer Different).
   apply SourceSchedulerQueueActorIdleRead.other_local;exact Different. }
 split;[exact After|split;[exact AfterQuiet|split]].
 - intros observer Active;destruct(Nat.eq_dec observer who)as[Equal|Different].
   + subst observer;rewrite OutAt in Active;contradiction.
   + change(SourceSchedulerQueueActorCallerProtocol.Valid V observer after).
     eapply SourceSchedulerQueueActorCallerProtocol.history;[exact Run|].
     unfold SourceSchedulerQueueActorCallerProtocol.Valid;rewrite SourceSchedulerQueueActorIdleRead.other by exact Different.
     apply Protocol;rewrite<-(OtherActors observer Different);exact Active.
 - split.
   + exact(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs _ _ Run EnterValid EnterQuiet Only).
   + exact(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs _ _ Run EnterValid EnterQuiet Finite).
Qed.
Theorem records hash base gate ds jobs who before after value:Call hash base gate ds jobs who before after value->
 SourceSchedulerQueueActorPacketOrigin.records V after=SourceSchedulerQueueActorPacketOrigin.records V before.
Proof.
 intro Run;exact(SourceSchedulerRecordTrace.ambient_frame V hash base gate ds jobs _ _(actual_body hash base gate ds jobs who before after value Run)).
Qed.
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->exists out value,
 Call hash base gate ds jobs who s out value /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some value)) /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 (forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer).
Proof.
 intros[Good[Quiet[Protocol[Only Finite]]]]At.
 pose proof(SourceSchedulerQueueActorIdleRead.valid V who s hash base gate ds jobs Good)as EnterValid.
 pose proof(SourceSchedulerQueueActorIdleRead.quiet V who s answer At Quiet)as EnterQuiet.
 destruct(SourceSchedulerQueueSelectedRead.complete V who hash base gate ds jobs(enter who s)(fun value=>SourceDeferredCallerProgram.Return(Some value))EnterValid EnterQuiet(SourceSchedulerQueueActorIdleRead.selected V who s))
 as[out[value[Selected[After[Ready[OutAt[Others Stable]]]]]]].
 pose proof(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Selected)as Run.
 assert(OtherActors:forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer).
 { intros observer Different;rewrite Others by exact Different;apply SourceSchedulerQueueActorIdleRead.other_local;exact Different. }
 assert(AfterProtocol:SourceSchedulerQueueActorActiveProtocol.Valid V out).
 { intros observer Active;destruct(Nat.eq_dec observer who)as[Equal|Different].
   - subst observer;rewrite OutAt in Active;contradiction.
   - change(SourceSchedulerQueueActorCallerProtocol.Valid V observer out);eapply SourceSchedulerQueueActorCallerProtocol.history;[exact Run|].
     unfold SourceSchedulerQueueActorCallerProtocol.Valid;rewrite SourceSchedulerQueueActorIdleRead.other by exact Different;apply Protocol;rewrite<-(OtherActors observer Different);exact Active. }
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet Only)as AfterOnly.
 pose proof(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet Finite)as AfterFinite.
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet)as[_[_ Physical]].
 exists out,value;split;[exists answer;split;[exact At|split;[exact Selected|exact OutAt]]|split].
 - split;[exact After|split;[exact Ready|split;[exact AfterProtocol|split;assumption]]].
 - split;[exact OutAt|split;[exact Stable|split;[exact Physical|exact OtherActors]]].
Qed.
End Payload.
End SourceSchedulerControlledLockedRead.
Print Assumptions SourceSchedulerControlledLockedRead.actual_body.
Print Assumptions SourceSchedulerControlledLockedRead.complete.
