(** A queue path retains the owner of every selected command.  Unlike the
    general actor execution, this relation has no routing step or command
    by another actor.  Physical reference ticks remain explicit and may
    advance another reader while the selected owner waits for its write.
    The projection to release control preserves every literal step. *)
From ConLeche Require Import Syntax SourceSchedulerReleaseControl
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorPhysicalHistory
 SourceSchedulerQueueActorTailProgress SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerRawDeferredExecution SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueCommandRecords SourceDeferredConcurrentRefs
 SourceDeferredCallerProgram SourceDeferredTreeModifyOnly SourceSchedulerMutexFinite
 SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueTrace.
Section Payload.
Context(V:Type)(owner:nat).
Inductive Step hash base gate ds jobs:
 SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |command:forall s out,
   SourceSchedulerQueueActorCommands.Step V owner hash base gate ds jobs
    (SourceSchedulerQueueActorState.caller V owner s)out->
   Step hash base gate ds jobs s(SourceSchedulerQueueActorState.select V owner s out)
 |count_tick:forall s caller ref event next,
   SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
   Step hash base gate ds jobs s(SourceSchedulerQueueActorExecution.refresh V s next)
 |tree_tick:forall s caller ref event next,
   SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s))=Some(ref,event)->
   SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
   Step hash base gate ds jobs s(SourceSchedulerQueueActorExecution.refresh V s next).
Inductive Runs hash base gate ds jobs:
 SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->
   Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Theorem actual_one hash base gate ds jobs s out:
 Step hash base gate ds jobs s out->
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out.
Proof.
 intro Run;destruct Run.
 - apply SourceSchedulerQueueActorExecution.command;exact H.
 - eapply SourceSchedulerQueueActorExecution.count_tick;eassumption.
 - eapply SourceSchedulerQueueActorExecution.tree_tick;eassumption.
Qed.
Theorem actual hash base gate ds jobs s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - constructor.
 - eapply SourceSchedulerQueueActorExecution.more;
   [exact(actual_one hash base gate ds jobs s mid First)|exact IH].
Qed.
Theorem append hash base gate ds jobs s mid out:
 Runs hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->
 Runs hash base gate ds jobs s out.
Proof.
 intro Run;induction Run as[s|s next mid First Rest IH];intro Tail.
 - exact Tail.
 - eapply more;[exact First|apply IH;exact Tail].
Qed.
Theorem one hash base gate ds jobs s out:
 Step hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs
  (SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Run Valid Quiet;exact(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out
  (actual_one hash base gate ds jobs s out Run)Valid Quiet).
Qed.
Theorem history hash base gate ds jobs s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs
  (SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Run Valid Quiet;exact(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs s out
  (actual hash base gate ds jobs s out Run)Valid Quiet).
Qed.
Theorem only hash base gate ds jobs s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.Quiet V s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intros Run Valid Quiet Only;exact(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s out
  (actual hash base gate ds jobs s out Run)Valid Quiet Only).
Qed.
Theorem finite_history hash base gate ds jobs s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.Quiet V s->
 SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V s)->
 SourceSchedulerMutexFinite.Good(SourceSchedulerQueueActorTailProgress.mutex V out).
Proof.
 intros Run Valid Quiet Finite;exact(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s out
  (actual hash base gate ds jobs s out Run)Valid Quiet Finite).
Qed.
Theorem control_one hash base gate ds jobs parent s out:
 Step hash base gate ds jobs s out->
 SourceSchedulerReleaseControl.Step V hash base gate ds jobs owner parent
  (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Queuing)
  (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Queuing).
Proof.
 intro Run;destruct Run.
 - apply SourceSchedulerReleaseControl.command;exact H.
 - eapply SourceSchedulerReleaseControl.queue_count_tick;eassumption.
 - eapply SourceSchedulerReleaseControl.queue_tree_tick;eassumption.
Qed.
Theorem control hash base gate ds jobs parent s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
  (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Queuing)
  (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Queuing).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - constructor.
 - eapply SourceSchedulerReleaseControl.more;
   [exact(control_one hash base gate ds jobs parent s mid First)|exact IH].
Qed.
Theorem finished hash base gate ds jobs parent s out answer:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorState.actors V out owner=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
  (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Queuing)
  (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Done answer)).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro At.
 - eapply SourceSchedulerReleaseControl.more;
   [apply SourceSchedulerReleaseControl.finish;exact At|constructor].
 - eapply SourceSchedulerReleaseControl.more;
   [exact(control_one hash base gate ds jobs parent s mid First)|apply IH;exact At].
Qed.
Theorem record_frame hash base gate ds jobs s out:
 Runs hash base gate ds jobs s out->
 SourceSchedulerQueueActorPacketOrigin.records V out=SourceSchedulerQueueActorPacketOrigin.records V s.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[reflexivity|].
 rewrite IH;destruct First;try reflexivity.
 eapply SourceSchedulerQueueCommandRecords.selected;exact H.
Qed.
End Payload.
End SourceSchedulerReleaseQueueTrace.
Print Assumptions SourceSchedulerReleaseQueueTrace.control.
Print Assumptions SourceSchedulerReleaseQueueTrace.finished.
Print Assumptions SourceSchedulerReleaseQueueTrace.record_frame.
