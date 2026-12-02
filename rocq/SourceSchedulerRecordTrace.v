(** Scheduler histories that retain the record array at every primitive
    step. Endpoint equality alone is deliberately insufficient to lift a
    release call into the pending-caller discipline. Release-loop proofs
    must supply this stronger property from their actual instructions. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourceSchedulerRecordTrace.
Section Payload.
Context(V:Type).
Definition records:=SourceSchedulerQueueActorPacketOrigin.records V.
Inductive Primitive hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |primitive_done:forall s,Primitive hash base gate ds jobs s s
 |primitive_more:forall s mid out,SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s mid->records mid=records s->
   Primitive hash base gate ds jobs mid out->Primitive hash base gate ds jobs s out.
Theorem primitive_actual hash base gate ds jobs before after:Primitive hash base gate ds jobs before after->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs before after.
Proof. intro Run;induction Run;[constructor|eapply SourceSchedulerQueueActorExecution.more;[exact H|exact IHRun]]. Qed.
Theorem primitive_frame hash base gate ds jobs before after:Primitive hash base gate ds jobs before after->records after=records before.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;exact H0]. Qed.
Theorem primitive_append hash base gate ds jobs before mid after:Primitive hash base gate ds jobs before mid->Primitive hash base gate ds jobs mid after->Primitive hash base gate ds jobs before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply primitive_more;[exact H|exact H0|apply IHRun;exact Tail]]. Qed.
Inductive Ambient hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |ambient_done:forall s,Ambient hash base gate ds jobs s s
 |ambient_more:forall s mid out,SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s mid->records mid=records s->
   Ambient hash base gate ds jobs mid out->Ambient hash base gate ds jobs s out.
Theorem ambient_actual hash base gate ds jobs before after:Ambient hash base gate ds jobs before after->
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs before after.
Proof. intro Run;induction Run;[constructor|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact H|exact IHRun]]. Qed.
Theorem ambient_frame hash base gate ds jobs before after:Ambient hash base gate ds jobs before after->records after=records before.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;exact H0]. Qed.
Theorem ambient_append hash base gate ds jobs before mid after:Ambient hash base gate ds jobs before mid->Ambient hash base gate ds jobs mid after->Ambient hash base gate ds jobs before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply ambient_more;[exact H|exact H0|apply IHRun;exact Tail]]. Qed.
Theorem lift hash base gate ds jobs before after:Primitive hash base gate ds jobs before after->Ambient hash base gate ds jobs before after.
Proof.
 intro Run;induction Run;[constructor|eapply ambient_more;[apply SourceSchedulerQueueActorAmbientExecution.primitive;exact H|exact H0|exact IHRun]].
Qed.
End Payload.
End SourceSchedulerRecordTrace.
