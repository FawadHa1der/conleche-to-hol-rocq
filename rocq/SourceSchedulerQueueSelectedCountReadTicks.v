(** Selected-command strengthening for the literal nextReady pop count read.
    The same primitive witnesses now retain the selected caller at every command. *)
(** Construct physical count-reference paths inside the simultaneous
    queue execution. Ticks may finish an overlapping reader or writer;
    every private continuation is retained while the real shared state advances. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave SourceDeferredConcurrentRefs
 SourceDeferredCountRelease SourceDeferredCountAwait SourceDeferredTreeAwait SourceDeferredMutexProjection
 SourceTypedRefProtocol SourceTypedRefGetProgress SourceTypedRefTickRuns SourceSchedulerReadFramedProgress
 SourceDeferredCriticalStages SourceSchedulerDeferredLock.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerQueueSelectedCountReadTicks.
Section Payload.
Context(V:Type)(owner:nat).
Definition ref s:=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerQueueActorExecution.raw V s).
Definition value s:=SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s))).
Definition Locals s out:=forall who,SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.actors V s who.
Theorem tick hash base gate ds jobs s caller raw event:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceTypedRefProtocol.tick caller(ref s)=Some(raw,event)->exists out,
 SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 ref out=raw /\ Locals s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Valid Quiet Tick.
 pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(proj1(proj2 Shared))as RawValid.
 destruct(SourceDeferredCountRelease.ticked _ caller raw event RawValid Tick)as[next[Observe[RawAfter Advanced]]].
 set(out:=SourceSchedulerQueueActorExecution.refresh V s next).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.count_tick;[exact Tick|exact Observe]).
 destruct(SourceSchedulerReleaseQueueTrace.one V owner hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[exact Step|split;[exact After|split;[exact Ready|split]]].
 - exact(SourceDeferredCountAwait.observed_count _ raw event next Observe).
 - split;[intro who;reflexivity|split].
   + exact(SourceDeferredMutexProjection.count_observed _ raw event next Observe).
   + split;[reflexivity|split;[reflexivity|exact(SourceDeferredTreeAwait.observed_count _ raw event next Observe)]].
Qed.
Theorem history hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->forall s,
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->ref s=first->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 ref out=last /\ Locals s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros s Valid Quiet Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Quiet|split;[exact Ref|split;[intro who;reflexivity|apply SourceSchedulerReadFramedProgress.stable_refl]]]]].
 - rewrite<-Ref in Tick.
   destruct(tick hash base gate ds jobs s caller middle event Valid Quiet Tick)as[mid[Step[MidValid[MidQuiet[MidRef[MidLocals MidStable]]]]]].
   destruct(IH mid MidValid MidQuiet MidRef)as[out[Tail[After[Ready[OutRef[OutLocals OutStable]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|exact Tail]|split;[exact After|split;[exact Ready|split;[exact OutRef|split]]]].
   + intro who;rewrite OutLocals;apply MidLocals.
   + eapply SourceSchedulerReadFramedProgress.stable_trans;[exact MidStable|exact OutStable].
Qed.
Theorem pending hash base gate ds jobs s who:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingGet->exists out result,
 SourceSchedulerReleaseQueueTrace.Runs V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inl result) /\ Locals s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Proof.
 intros Valid Quiet Waiting;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(proj1(proj2 Shared))as RawValid.
 destruct(SourceTypedRefGetProgress.complete nat unit(ref s)who(value s)(proj1(proj2(proj2 RawValid)))Waiting)as[events[last[result[Run[Bound Reply]]]]].
 destruct(history hash base gate ds jobs _ _ _ Run s Valid Quiet eq_refl)as[out[Trace[After[Ready[OutRef[OutLocals OutStable]]]]]].
 exists out,result;split;[exact Trace|split;[exact After|split;[exact Ready|split;[rewrite OutRef;exact Reply|split;assumption]]]].
Qed.
End Payload.
End SourceSchedulerQueueSelectedCountReadTicks.
Print Assumptions SourceSchedulerQueueSelectedCountReadTicks.pending.
