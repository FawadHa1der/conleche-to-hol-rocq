(** Pending source count updates complete through actual count-reference
    ticks even when a reader holds the cell. Every tick is instrumented
    by the real count observer and preserves the retained continuation. *)
From ConLeche Require Import SourceSchedulerCountModifyCaller SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceDeferredConcurrentRefs SourceDeferredCountRelease
 SourceDeferredCountModifyAwait SourceDeferredRawFrames SourceTypedRefReadersProgress SourceTypedRefTickRuns
 SourceTypedRefProtocol SourceTypedRefSingleWriter SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceSchedulerDeferredCallerExecution SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps.
Unset Implicit Arguments.
Module SourceSchedulerCountCallerProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition ref(s:SourceSchedulerCountModifyCaller.State V):=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)).
Definition value(s:SourceSchedulerCountModifyCaller.State V):=SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)))).
Theorem tick hash base gate ds jobs s caller raw event:
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->SourceTypedRefProtocol.tick caller(ref s)=Some(raw,event)->exists out,
 SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out /\ SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\
 ref out=raw /\ SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s.
Proof.
 intros Valid Tick;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceDeferredCountRelease.ticked _ caller raw event RawValid Tick)as[next[Observe[RawAfter Actual]]].
 set(out:=SourceSchedulerCountModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerCountModifyCaller.shared V s)next)(SourceSchedulerCountModifyCaller.control V s)).
 assert(Step:SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerCountModifyCaller.raw.
   - eapply SourceDeferredCountModifyAwait.tick;[exact Tick|exact Observe].
   - eapply SourceDeferredRawFrames.count_observed;exact Observe. }
 exists out;split;[exact Step|split;[eapply SourceSchedulerCountModifyCaller.one;[exact Valid|exact Step]|split]].
 - exact(SourceDeferredCountModifyAwait.observed_count _ raw event next Observe).
 - reflexivity.
Qed.
Theorem history hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->forall s,
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->ref s=first->exists out,
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\ ref out=last /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s.
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros s Valid Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Ref|reflexivity]]].
 - rewrite<-Ref in Tick.
   destruct(tick hash base gate ds jobs s caller middle event Valid Tick)as[mid[Step[MidValid[MidRef MidControl]]]].
   destruct(IH mid MidValid MidRef)as[out[Tail[After[OutRef OutControl]]]].
   exists out;split;[eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Step|exact Tail]|split;[exact After|split;[exact OutRef|rewrite OutControl;exact MidControl]]].
Qed.
Theorem pending hash base gate ds jobs s op:
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->
 SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr tt) /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s.
Proof.
 intros Valid Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 pose proof(proj2(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold ref in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefReadersProgress.complete nat unit(ref s)who(SourceSchedulerCountModifyCaller.callback op)(value s)(proj1(proj2(proj2 RawValid)))Safe Waiting)
 as[events[last[Run[Bound Reply]]]].
 destruct(history hash base gate ds jobs _ _ _ Run s Valid eq_refl)as[out[Trace[After[OutRef OutControl]]]].
 exists out;split;[exact Trace|split;[exact After|split;[|exact OutControl]]].
 rewrite OutRef;destruct op;exact Reply.
Qed.
End Payload.
End SourceSchedulerCountCallerProgress.
Print Assumptions SourceSchedulerCountCallerProgress.pending.
