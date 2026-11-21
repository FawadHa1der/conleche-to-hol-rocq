(** The complete deferred-call machine derives pending-pop origins at
    invocation and carries them through every primitive handoff. Its
    literal source trace records only successful removals that are ready
    in the actual final scheduler history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerDeferredCallerPreservation SourceSchedulerDeferredCallerExecution SourceSchedulerTreeCallerOrigin
 SourceSchedulerOtherCallerTraces SourceSchedulerReadyMonotone SourceSchedulerRawDeferredState
 SourceDeferredCallerProgram SourceDeferredCallerEventReady SourceSchedulerCountReadCaller
 SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCallerResultTrace.
Section Payload.
Context(V:Type)(who:nat).
Definition Origin hash base gate ds jobs(s:SourceSchedulerDeferredCallerState.State V):Prop:=
 match s with SourceSchedulerDeferredCallerState.Tree _ caller=>SourceSchedulerTreeCallerOrigin.Origin V who hash base gate ds jobs caller|_=>True end.
Definition Ready s:=SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerDeferredCallerState.shared V s)).
Theorem preserved hash base gate ds jobs s out:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->Origin hash base gate ds jobs s->
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->Origin hash base gate ds jobs out.
Proof.
 intros Valid Before Run;destruct Run;try exact I.
 eapply SourceSchedulerTreeCallerOrigin.preserved;[exact Valid|exact Before|exact H].
Qed.
Theorem trace hash base gate ds jobs s out:Origin hash base gate ds jobs s->
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s out->exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerDeferredCallerState.view V s)events(SourceSchedulerDeferredCallerState.view V out) /\ SourceDeferredCallerEventReady.Good(Ready out)events.
Proof.
 intros Before Run;destruct Run as[s next|s records next|s next|s op next|s next|
 s program At|s program At|s program At|s program At|
 s out Actual|s out Actual|s out Actual|s out Actual|s program event out next Actual|
 s kept records next out Idle Own Layout Call|s next out Idle Own Call].
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[];split;[cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerCountReadCaller.view;rewrite At;constructor|constructor].
 - exists[];split;[cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerTreeModifyCaller.view;rewrite At;constructor|constructor].
 - exists[];split;[cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerCountModifyCaller.view;rewrite At;constructor|constructor].
 - exists[];split;[cbn[SourceSchedulerDeferredCallerState.view];unfold SourceSchedulerDeferredLockCaller.view;rewrite At;constructor|constructor].
 - exact(SourceSchedulerOtherCallerTraces.read V who hash base gate ds jobs s out Actual _).
 - exact(SourceSchedulerTreeCallerOrigin.trace V who hash base gate ds jobs s out Before Actual).
 - exact(SourceSchedulerOtherCallerTraces.count V who hash base gate ds jobs s out Actual _).
 - exact(SourceSchedulerOtherCallerTraces.lock V who hash base gate ds jobs s out Actual _).
 - exists[event];exact(SourceSchedulerOtherCallerTraces.tail V who s program event out next Actual _).
 - exists[];split;constructor.
 - exists[];split;constructor.
Qed.
Theorem history hash base gate ds jobs s out:
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs s out->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->Origin hash base gate ds jobs s->
 Origin hash base gate ds jobs out /\ exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerDeferredCallerState.view V s)events(SourceSchedulerDeferredCallerState.view V out) /\ SourceDeferredCallerEventReady.Good(Ready out)events.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Valid Before.
 - split;[exact Before|exists[];split;constructor].
 - pose proof(SourceSchedulerDeferredCallerPreservation.preserved V who hash base gate ds jobs s mid Valid First)as MidValid.
   pose proof(preserved hash base gate ds jobs s mid Valid Before First)as MidOrigin.
   destruct(IH MidValid MidOrigin)as[After[events[Suffix GoodSuffix]]].
   destruct(trace hash base gate ds jobs s mid Before First)as[prefix[Prefix GoodPrefix]].
   pose proof(proj1(proj2(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs mid out Rest MidValid)))as Physical.
   pose proof(proj1(SourceSchedulerReadyMonotone.history V hash base gate ds jobs _ _ Physical))as Included.
   split;[exact After|exists(prefix++events);split].
   + eapply SourceDeferredCallerProgram.append;[exact Prefix|exact Suffix].
   + apply Forall_app;split;[eapply SourceDeferredCallerEventReady.monotone;[exact Included|exact GoodPrefix]|exact GoodSuffix].
Qed.
Theorem pop_ready hash base gate ds jobs s out key:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)
 (SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(Some key)))->
 In key(SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V out)).
Proof.
 intros Valid Run;destruct(history hash base gate ds jobs _ _ Run Valid I)as[_[events[Program Good]]].
 eapply SourceDeferredCallerEventReady.pop;[exact Program|exact Good].
Qed.
End Payload.
End SourceSchedulerCallerResultTrace.
Print Assumptions SourceSchedulerCallerResultTrace.history.
Print Assumptions SourceSchedulerCallerResultTrace.pop_ready.
