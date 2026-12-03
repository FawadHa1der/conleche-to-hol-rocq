(** Owner-selected strengthening of SourceSchedulerQueueActorCountStageTicks.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Reader-draining paths leave the critical section control unchanged.
    Each selected physical count tick retains its actual observation, so
    the writer release can be connected to exactly one stage advance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCountTicks
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredCountRelease SourceDeferredCountAwait SourceDeferredTreeAwait
 SourceDeferredMutexProjection SourceSchedulerCountStageProgress SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefReaderDrain
 SourceSchedulerReadFramedProgress.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueCountTicks.
Section Payload.
Context(V:Type)(owner:nat).
Definition stage s:=SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s).
Theorem tick hash base gate ds jobs s caller raw event:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceTypedRefProtocol.tick caller(SourceSchedulerQueueActorCountTicks.ref V s)=Some(raw,event)->exists out,
 SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorCountTicks.ref V out=raw /\ SourceSchedulerQueueActorCountTicks.Locals V s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)raw event=Some(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intros Valid Quiet Tick;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 destruct(SourceDeferredCountRelease.ticked _ caller raw event(proj1(proj2 Shared))Tick)as[next[Observe[RawAfter Advanced]]].
 set(out:=SourceSchedulerQueueActorExecution.refresh V s next).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.count_tick;[exact Tick|exact Observe]).
 destruct(SourceSchedulerReleaseQueueTrace.one V owner hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[exact Step|split;[exact After|split;[exact Ready|split]]].
 - exact(SourceDeferredCountAwait.observed_count _ raw event next Observe).
 - split;[intro who;reflexivity|split;[|exact Observe]].
   split;[exact(SourceDeferredMutexProjection.count_observed _ raw event next Observe)|split;[reflexivity|split;[reflexivity|exact(SourceDeferredTreeAwait.observed_count _ raw event next Observe)]]].
Qed.
Theorem readers hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->SourceTypedRefReaderDrain.ReadEvents nat unit events->forall s,
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorCountTicks.ref V s=first->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorCountTicks.ref V out=last /\ SourceSchedulerQueueActorCountTicks.Locals V s out /\ SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\ stage out=stage s.
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros Pure s Valid Quiet Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Quiet|split;[exact Ref|split;[intro who;reflexivity|split;[apply SourceSchedulerReadFramedProgress.stable_refl|reflexivity]]]]]].
 - inversion Pure as[|entry tail Head Tail];subst entry tail;cbn[snd]in Head;rewrite<-Ref in Tick.
   destruct(tick hash base gate ds jobs s caller middle event Valid Quiet Tick)as[mid[Step[MidValid[MidQuiet[MidRef[MidLocals[MidStable Observe]]]]]]].
   destruct(IH Tail mid MidValid MidQuiet MidRef)as[out[Trace[After[Ready[OutRef[OutLocals[OutStable OutStage]]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step|exact Trace]|split;[exact After|split;[exact Ready|split;[exact OutRef|split]]]].
   + intro who;rewrite OutLocals;apply MidLocals.
   + split;[eapply SourceSchedulerReadFramedProgress.stable_trans;[exact MidStable|exact OutStable]|].
     rewrite OutStage;unfold stage;eapply SourceSchedulerCountStageProgress.observed_read;[exact Head|exact Observe].
Qed.
End Payload.
End SourceSchedulerReleaseQueueCountTicks.
Print Assumptions SourceSchedulerReleaseQueueCountTicks.readers.
