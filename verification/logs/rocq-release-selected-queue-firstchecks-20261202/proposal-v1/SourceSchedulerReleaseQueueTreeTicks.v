(** Owner-selected strengthening of SourceSchedulerQueueActorTreeTicks.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Actual tree modifier ticks execute inside simultaneous queue history.
    The exclusive source tree writer finishes in two ticks, preserving all
    private controls and advancing the critical section exactly once. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCountTicks
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredTreeRelease SourceDeferredTreeAwait SourceDeferredCountModifyAwait
 SourceDeferredMutexProjection SourceSchedulerTreeFramedProgress SourceTypedRefProtocol SourceTypedRefModifyProgress
 SourceTypedRefSingleWriter SourceDeferredTreeModifyOnly SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceTreeCore SourceDeferredRefCalls.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueTreeTicks.
Section Payload.
Context(V:Type)(owner:nat).
Definition ref s:=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerQueueActorExecution.raw V s).
Definition stage s:=SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s).
Definition value s:=SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(stage s)).
Definition Stable(s out:SourceSchedulerRawDeferredState.State V):=
 SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)) /\ SourceSchedulerRawDeferredState.routing V out=SourceSchedulerRawDeferredState.routing V s /\
 SourceSchedulerRawDeferredState.transaction V out=SourceSchedulerRawDeferredState.transaction V s /\ SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s).
Lemma stable_trans s mid out:Stable s mid->Stable mid out->Stable s out.
Proof. intros[A[B[C D]]][E[F[G H]]];split;[rewrite E;exact A|split;[rewrite F;exact B|split;[rewrite G;exact C|rewrite H;exact D]]]. Qed.
Theorem tick hash base gate ds jobs s who raw event:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceTypedRefProtocol.tick who(ref s)=Some(raw,event)->exists out,
 SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 ref out=raw /\ SourceSchedulerQueueActorCountTicks.Locals V s out /\ Stable(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)raw event=Some(SourceSchedulerQueueActorExecution.raw V out).
Proof.
 intros Valid Quiet Tick;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared.
 destruct(SourceDeferredTreeRelease.ticked _ who raw event(proj1(proj2 Shared))Tick)as[next[Observe[RawAfter Advanced]]].
 set(out:=SourceSchedulerQueueActorExecution.refresh V s next).
 assert(Step:SourceSchedulerReleaseQueueTrace.Step V owner hash base gate ds jobs s out)by(eapply SourceSchedulerReleaseQueueTrace.tree_tick;[exact Tick|exact Observe]).
 destruct(SourceSchedulerReleaseQueueTrace.one V owner hash base gate ds jobs s out Step Valid Quiet)as[After[Ready Physical]].
 exists out;split;[exact Step|split;[exact After|split;[exact Ready|split]]].
 - exact(SourceDeferredTreeAwait.observed_tree _ raw event next Observe).
 - split;[intro observer;reflexivity|split;[|exact Observe]].
   split;[exact(SourceDeferredMutexProjection.tree_observed _ raw event next Observe)|split;[reflexivity|split;[reflexivity|exact(SourceDeferredCountModifyAwait.observed_tree _ raw event next Observe)]]].
Qed.
Theorem two hash base gate ds jobs s who f:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingModify f->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V owner hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr(fst(f(value s)))) /\ SourceSchedulerQueueActorCountTicks.Locals V s out /\
 Stable(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out) /\ SourceSchedulerDeferredLock.advance who(stage s)=Some(stage out).
Proof.
 intros Valid Quiet Only Waiting;pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)as Shared;pose proof(proj1(proj2 Shared))as RawValid.
 pose proof(proj1(proj2(proj2(proj2 RawValid))))as Safe;pose proof(Safe who)as Permit.
 unfold ref,SourceSchedulerQueueActorExecution.raw in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefModifyProgress.complete SourceTreeCore.Tree SourceDeferredRefCalls.Reply(ref s)who f(value s)(proj1(proj2 RawValid))Only Safe Waiting)
 as[rawMid[rawOut[First[Second Reply]]]].
 destruct(tick hash base gate ds jobs s who rawMid SourceTypedRefProtocol.Silent Valid Quiet First)as[mid[Step1[MidValid[MidQuiet[MidRef[MidLocals[MidStable Observe1]]]]]]].
 rewrite<-MidRef in Second.
 destruct(tick hash base gate ds jobs mid who rawOut _ MidValid MidQuiet Second)as[out[Step2[After[AfterQuiet[OutRef[OutLocals[OutStable Observe2]]]]]]].
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.more;[exact Step1|eapply SourceSchedulerReleaseQueueTrace.more;[exact Step2|constructor]]|split;[exact After|split;[exact AfterQuiet|split]]].
 - rewrite OutRef;exact Reply.
 - split;[intro observer;rewrite OutLocals;apply MidLocals|split;[eapply stable_trans;[exact MidStable|exact OutStable]|]].
   pose proof(SourceSchedulerTreeFramedProgress.observed_silent _ rawMid _ Observe1)as MidStage.
   pose proof(SourceSchedulerTreeFramedProgress.observed_modify _ rawOut who _ _ _ _ Observe2)as Advance.
   change(SourceSchedulerDeferredLock.advance who(stage mid)=Some(stage out))in Advance.
   change(stage mid=stage s)in MidStage;rewrite MidStage in Advance;exact Advance.
Qed.
End Payload.
End SourceSchedulerReleaseQueueTreeTicks.
Print Assumptions SourceSchedulerReleaseQueueTreeTicks.two.
