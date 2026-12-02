(** An unchanged append-only publication ledger certifies record
    preservation at every intermediate queue step. This derives a framed
    trace from real queue execution and its stronger ledger endpoint. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerRawPublicationMeasure SourceSchedulerRecordTrace
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourceSchedulerQueuePublicationMeasure.
Section Payload.
Context(V:Type).
Definition size s:=SourceSchedulerRawPublicationMeasure.size V(SourceSchedulerQueueActorState.shared V s).
Theorem primitive_one hash base gate ds jobs before after:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs before after->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs before->SourceSchedulerQueueActorState.Quiet V before->
 size before<=size after /\ (size before=size after->SourceSchedulerRecordTrace.records V after=SourceSchedulerRecordTrace.records V before).
Proof.
 intros Actual Valid Quiet;destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs before after Actual Valid Quiet)as[After[Ready Physical]].
 exact(SourceSchedulerRawPublicationMeasure.history V hash base gate ds jobs _ _ Physical).
Qed.
Theorem primitive_growth hash base gate ds jobs before after:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs before after->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs before->SourceSchedulerQueueActorState.Quiet V before->size before<=size after.
Proof.
 intros Actual Valid Quiet;destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs before after Actual Valid Quiet)as[After[Ready Physical]].
 exact(proj1(SourceSchedulerRawPublicationMeasure.history V hash base gate ds jobs _ _ Physical)).
Qed.
Theorem primitive_trace hash base gate ds jobs before after:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs before after->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs before->SourceSchedulerQueueActorState.Quiet V before->
 size before=size after->SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs before after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Valid Quiet Equal.
 - constructor.
 - destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s mid First Valid Quiet)as[MidValid[MidQuiet Physical]].
   destruct(primitive_one hash base gate ds jobs s mid First Valid Quiet)as[FirstGrowth Frame].
   pose proof(primitive_growth hash base gate ds jobs mid out Rest MidValid MidQuiet)as RestGrowth.
   assert(FirstEqual:size s=size mid)by lia;assert(RestEqual:size mid=size out)by lia.
   eapply SourceSchedulerRecordTrace.primitive_more;[exact First|apply Frame;exact FirstEqual|apply IH;assumption].
Qed.
Theorem ambient_one hash base gate ds jobs before after:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs before after->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->size before<=size after /\ (size before=size after->SourceSchedulerRecordTrace.records V after=SourceSchedulerRecordTrace.records V before).
Proof.
 intro Run;destruct Run as[s out Actual|s who answer call At Phase|s who answer operation mutex At Allowed Actual];intro Valid.
 - exact(primitive_one hash base gate ds jobs s out Actual(proj1 Valid)(proj1(proj2 Valid))).
 - split;[apply Nat.le_refl|intro;reflexivity].
 - split;[apply Nat.le_refl|intro;reflexivity].
Qed.
Theorem ambient_growth hash base gate ds jobs before after:SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs before after->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->size before<=size after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Valid;[apply Nat.le_refl|].
 pose proof(proj1(ambient_one hash base gate ds jobs s mid First Valid))as Grow.
 pose proof(IH(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s mid First Valid))as Tail;lia.
Qed.
Theorem ambient_trace hash base gate ds jobs before after:SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs before after->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs before->size before=size after->SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs before after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Valid Equal;[constructor|].
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s mid First Valid)as MidValid.
 destruct(ambient_one hash base gate ds jobs s mid First Valid)as[FirstGrowth Frame].
 pose proof(ambient_growth hash base gate ds jobs mid out Rest MidValid)as RestGrowth.
 assert(FirstEqual:size s=size mid)by lia;assert(RestEqual:size mid=size out)by lia.
 eapply SourceSchedulerRecordTrace.ambient_more;[exact First|apply Frame;exact FirstEqual|apply IH;assumption].
Qed.
End Payload.
End SourceSchedulerQueuePublicationMeasure.
