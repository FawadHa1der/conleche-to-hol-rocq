(** Source unlock and notify instructions at the paired scheduler
    boundary. A successful computed unlock supplies its transaction witness.
    A notification with no sleepers is an explicit primitive state stutter. *)
From ConLeche Require Import SourceDeferredCallerProgram SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution
 SourceSchedulerRawDeferredFinish SourceSchedulerDeferredActions SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution.
Unset Implicit Arguments.
Module SourceSchedulerDeferredTailCaller.
Section Payload.
Context(V:Type)(who:nat).
Theorem finish_step hash base gate ds jobs s out:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredFinish.finish V who s=Some out->SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out.
Proof.
 intros Before Call;destruct(SourceSchedulerRawDeferredState.transaction V s)as[tx|]eqn:Busy.
 - eapply SourceSchedulerRawDeferredExecution.finish;[exact Busy|exact Call].
 - pose proof(proj2(proj2 Before))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;destruct Related as[Inactive Aligned].
   unfold SourceSchedulerRawDeferredFinish.finish,SourceSchedulerDeferredLock.finish in Call;rewrite Inactive in Call;discriminate.
Qed.
Inductive Notify:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |wake:forall s sleeper mutex,SourceSchedulerMutex.wake sleeper(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->Notify s(SourceSchedulerDeferredActions.sync V s mutex)
 |empty:forall s,(forall sleeper,SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))sleeper<>SourceSchedulerMutex.Sleeping)->Notify s s.
Theorem notified hash base gate ds jobs s out:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->Notify s out->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out.
Proof.
 intros Before Call;destruct Call as[s sleeper mutex Call|s Empty];split.
 - eapply SourceSchedulerDeferredActions.notified;[exact Before|exact Call].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.notify;exact Call|reflexivity]|constructor].
 - exact Before.
 - constructor.
Qed.
Theorem notification_primitive s out:Notify s out->SourceSchedulerMutex.Step(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))).
Proof.
 intro Call;destruct Call as[s sleeper mutex Call|s Empty].
 - eapply SourceSchedulerMutex.notify_one;exact Call.
 - apply SourceSchedulerMutex.notify_empty;exact Empty.
Qed.
Inductive Step:SourceSchedulerRawDeferredState.State V->SourceDeferredCallerProgram.Program->SourceDeferredCallerProgram.Event->SourceSchedulerRawDeferredState.State V->SourceDeferredCallerProgram.Program->Prop:=
 |unlock:forall s next out,SourceSchedulerRawDeferredFinish.finish V who s=Some out->Step s(SourceDeferredCallerProgram.Unlock next)SourceDeferredCallerProgram.Unlocked out next
 |notify:forall s next out,Notify s out->Step s(SourceDeferredCallerProgram.NotifyOne next)SourceDeferredCallerProgram.Notified out next.
Theorem one hash base gate ds jobs s program event out next:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->Step s program event out next->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out /\ SourceDeferredCallerProgram.Step program event next.
Proof.
 intros Before Run;destruct Run as[s next out Call|s next out Call].
 - pose proof(finish_step hash base gate ds jobs s out Before Call)as Actual;split;[eapply SourceSchedulerRawDeferredExecution.one;[exact Before|exact Actual]|split;[eapply SourceSchedulerRawDeferredExecution.more;[exact Actual|constructor]|constructor]].
 - destruct(notified hash base gate ds jobs s out Before Call)as[Valid Actual];split;[exact Valid|split;[exact Actual|constructor]].
Qed.
End Payload.
End SourceSchedulerDeferredTailCaller.
Print Assumptions SourceSchedulerDeferredTailCaller.one.
Print Assumptions SourceSchedulerDeferredTailCaller.notification_primitive.
