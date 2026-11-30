(** nextReady reads deferredN while holding the idle mutex. This
    read uses the actual invocation, reference ticks and retained reply,
    with a private result slot recording the returned natural number.
    Its caller is outside the queue lock grammar during that read.
    Other active queue callers keep their grammar; the full mutex is
    unchanged. The endpoint is suitable for the source wait test, but
    placement of this path in the entire worker remains separate. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorCallerProtocol SourceSchedulerQueueActorReadProgress SourceSchedulerReadFramedProgress
 SourceSchedulerActorQuiet SourceSchedulerDeferredCallerState SourceDeferredCallerProgram
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorTailProgress
 SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredState SourceSchedulerQueueActorPaths.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorIdleRead.
Section Payload.
Context(V:Type).
Definition program:=SourceDeferredCallerProgram.ReadCount(fun value=>SourceDeferredCallerProgram.Return(Some value)).
Definition enter who s:=SourceSchedulerQueueActorState.select V who s(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerQueueActorState.shared V s)program).
Theorem selected who s:SourceSchedulerQueueActorState.actors V(enter who s)who=SourceSchedulerQueueActorState.Ready program.
Proof. unfold enter;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity. Qed.
Theorem other who s observer:observer<>who->SourceSchedulerQueueActorState.caller V observer(enter who s)=SourceSchedulerQueueActorState.caller V observer s.
Proof.
 intro Different;unfold enter,SourceSchedulerQueueActorState.caller,SourceSchedulerQueueActorState.select;cbn[SourceSchedulerQueueActorState.shared SourceSchedulerQueueActorState.actors SourceSchedulerDeferredCallerState.shared];apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.
Theorem other_local who s observer:observer<>who->SourceSchedulerQueueActorState.actors V(enter who s)observer=SourceSchedulerQueueActorState.actors V s observer.
Proof. intro Different;unfold enter;apply SourceSchedulerQueueActorPaths.other;exact Different. Qed.
Theorem valid who s hash base gate ds jobs:SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(enter who s).
Proof.
 intros Before observer;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;unfold enter;rewrite SourceSchedulerQueueActorState.selected;exact(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Before).
 - rewrite other by exact Different;apply Before.
Qed.
Theorem quiet who s answer:SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.Quiet V(enter who s).
Proof.
 intros At Before observer;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;unfold enter;rewrite SourceSchedulerQueueActorState.selected;pose proof(Before who)as Ready;unfold SourceSchedulerQueueActorState.caller in Ready;rewrite At in Ready;exact Ready.
 - rewrite other by exact Different;apply Before.
Qed.
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->exists out value,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(enter who s)out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some value)) /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 (forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer).
Proof.
 intros[Good[Quiet[Protocol[Only Finite]]]]At.
 pose proof(valid who s hash base gate ds jobs Good)as EnterValid.
 pose proof(quiet who s answer At Quiet)as EnterQuiet.
 destruct(SourceSchedulerQueueActorReadProgress.complete V who hash base gate ds jobs(enter who s)(fun value=>SourceDeferredCallerProgram.Return(Some value))EnterValid EnterQuiet(selected who s))
 as[out[value[Run[After[Ready[OutAt[Others Stable]]]]]]].
 assert(OtherActors:forall observer,observer<>who->SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer).
 { intros observer Different;rewrite Others by exact Different;apply other_local;exact Different. }
 assert(AfterProtocol:SourceSchedulerQueueActorActiveProtocol.Valid V out).
 { intros observer Active;destruct(Nat.eq_dec observer who)as[Equal|Different].
   - subst observer;rewrite OutAt in Active;contradiction.
   - change(SourceSchedulerQueueActorCallerProtocol.Valid V observer out);eapply SourceSchedulerQueueActorCallerProtocol.history;[exact Run|].
     unfold SourceSchedulerQueueActorCallerProtocol.Valid;rewrite other by exact Different;apply Protocol;rewrite<-(OtherActors observer Different);exact Active. }
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet Only)as AfterOnly.
 pose proof(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet Finite)as AfterFinite.
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs(enter who s)out Run EnterValid EnterQuiet)as[_[_ Physical]].
 exists out,value;split;[exact Run|split].
 - split;[exact After|split;[exact Ready|split;[exact AfterProtocol|split;assumption]]].
 - split;[exact OutAt|split;[exact Stable|split;[exact Physical|exact OtherActors]]].
Qed.
End Payload.
End SourceSchedulerQueueActorIdleRead.
Print Assumptions SourceSchedulerQueueActorIdleRead.complete.
