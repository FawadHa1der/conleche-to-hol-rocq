(** Every ambient queue/idle history expands to the actual shared
    scheduler protocol. Literal call entry changes only private control;
    queue steps and idle synchronization retain their concrete execution. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorIdleMutex SourceSchedulerRawDeferredExecution.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorAmbientProjection.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module RX:=SourceSchedulerRawDeferredExecution.
Section Payload.
Context(V:Type).
Theorem append hash base gate ds jobs s mid out:RX.Runs V hash base gate ds jobs s mid->RX.Runs V hash base gate ds jobs mid out->RX.Runs V hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply RX.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem one hash base gate ds jobs s out:AM.Step V hash base gate ds jobs s out->AM.Valid V hash base gate ds jobs s->
 RX.Runs V hash base gate ds jobs(AS.shared V s)(AS.shared V out).
Proof.
 intro Run;destruct Run as[s out Actual|s who answer call At Phase|s who answer operation mutex At Allowed Actual];intro Before.
 - assert(Single:AX.Runs V hash base gate ds jobs s out)by(eapply AX.more;[exact Actual|constructor]).
   exact(proj2(proj2(AX.history V hash base gate ds jobs s out Single(proj1 Before)(proj1(proj2 Before))))).
 - constructor.
 - eapply RX.more;[eapply SourceSchedulerQueueActorIdleMutex.actual;[exact Allowed|exact Actual]|constructor].
Qed.
Theorem history hash base gate ds jobs s out:AM.Runs V hash base gate ds jobs s out->AM.Valid V hash base gate ds jobs s->
 RX.Runs V hash base gate ds jobs(AS.shared V s)(AS.shared V out).
Proof.
 intro Run;induction Run;intro Before;[constructor|].
 eapply append;[eapply one;[exact H|exact Before]|apply IHRun;eapply AM.one;[exact H|exact Before]].
Qed.
End Payload.
End SourceSchedulerQueueActorAmbientProjection.
Print Assumptions SourceSchedulerQueueActorAmbientProjection.history.
