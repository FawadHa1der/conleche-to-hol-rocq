(** Owner-selected strengthening of SourceSchedulerQueueActorCountStageProgress.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** A pending count writer completes inside simultaneous execution.
    Reader draining preserves the stage; the two actual writer ticks
    advance that stage exactly once and retain the unit reply. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorCountTicks SourceSchedulerQueueActorCountStageTicks SourceSchedulerCountStageProgress
 SourceSchedulerCountModifyCaller SourceSchedulerRawDeferredState SourceSchedulerReadFramedProgress
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceTypedRefReaderDrain SourceTypedRefModifyProgress
 SourceTypedRefProtocol SourceTypedRefSingleWriter.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueCountTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueCountProgress.
Section Payload.
Context(V:Type)(who:nat).
Theorem pending hash base gate ds jobs s op:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V s)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceTypedRefProtocol.threads(SourceSchedulerQueueActorCountTicks.ref V out)who=SourceTypedRefProtocol.Returned(inr tt) /\ SourceSchedulerQueueActorCountTicks.Locals V s out /\
 SourceSchedulerReadFramedProgress.Stable V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceSchedulerDeferredLock.advance who(SourceSchedulerReleaseQueueCountTicks.stage V s)=Some(SourceSchedulerReleaseQueueCountTicks.stage V out).
Proof.
 intros Valid Quiet Waiting;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 pose proof(proj1(proj2 Shared))as RawValid;pose proof(proj2(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold SourceSchedulerQueueActorCountTicks.ref,SourceSchedulerQueueActorExecution.raw in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefReaderDrain.drain nat unit(SourceSchedulerQueueActorCountTicks.ref V s)who(SourceSchedulerCountModifyCaller.callback op)(SourceSchedulerQueueActorCountTicks.value V s)(proj1(proj2(proj2 RawValid)))Safe Waiting)
 as[events[rawMid[Drain[Pure[Bound[Cell MidWaiting]]]]]].
 destruct(SourceSchedulerReleaseQueueCountTicks.readers V who hash base gate ds jobs _ _ _ Drain Pure s Valid Quiet eq_refl)
 as[mid[Prefix[MidValid[MidQuiet[MidRef[MidLocals[MidStable MidStage]]]]]]].
 rewrite<-MidRef in Cell,MidWaiting.
 destruct(SourceTypedRefModifyProgress.ticks nat unit(SourceSchedulerQueueActorCountTicks.ref V mid)who(SourceSchedulerCountModifyCaller.callback op)(SourceSchedulerQueueActorCountTicks.value V s)Cell MidWaiting)as[rawHeld[rawOut[First[Second Reply]]]].
 destruct(SourceSchedulerReleaseQueueCountTicks.tick V who hash base gate ds jobs mid who rawHeld SourceTypedRefProtocol.Silent MidValid MidQuiet First)
 as[held[Step1[HeldValid[HeldQuiet[HeldRef[HeldLocals[HeldStable Observe1]]]]]]].
 rewrite<-HeldRef in Second.
 destruct(SourceSchedulerReleaseQueueCountTicks.tick V who hash base gate ds jobs held who rawOut _ HeldValid HeldQuiet Second)
 as[out[Step2[After[AfterQuiet[OutRef[OutLocals[OutStable Observe2]]]]]]].
 exists out;split.
 - eapply SourceSchedulerReleaseQueueTrace.append;[exact Prefix|eapply SourceSchedulerReleaseQueueTrace.more;[exact Step1|eapply SourceSchedulerReleaseQueueTrace.more;[exact Step2|constructor]]].
 - split;[exact After|split;[exact AfterQuiet|split]].
   + rewrite OutRef;destruct op;exact Reply.
   + split.
     * intro observer;rewrite OutLocals,HeldLocals;apply MidLocals.
     * split.
       -- eapply SourceSchedulerReadFramedProgress.stable_trans;[exact MidStable|eapply SourceSchedulerReadFramedProgress.stable_trans;[exact HeldStable|exact OutStable]].
       -- pose proof(SourceSchedulerCountStageProgress.observed_read _ rawHeld SourceTypedRefProtocol.Silent _ I Observe1)as HeldStage.
          pose proof(SourceSchedulerCountStageProgress.observed_modify _ rawOut who _ _ _ _ Observe2)as Advance.
          change(SourceSchedulerDeferredLock.advance who(SourceSchedulerReleaseQueueCountTicks.stage V held)=Some(SourceSchedulerReleaseQueueCountTicks.stage V out))in Advance.
          change(SourceSchedulerReleaseQueueCountTicks.stage V held=SourceSchedulerReleaseQueueCountTicks.stage V mid)in HeldStage.
          rewrite HeldStage,MidStage in Advance;exact Advance.
Qed.
End Payload.
End SourceSchedulerReleaseQueueCountProgress.
Print Assumptions SourceSchedulerReleaseQueueCountProgress.pending.
