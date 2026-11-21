(** Concrete reference ticks lift into the actual source caller. A
    waiting tree callback has a two-tick execution to its exact returned
    result; writer permission is recovered from the reachable raw state. *)
From ConLeche Require Import SourceSchedulerTreeModifyCaller SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceDeferredConcurrentRefs SourceDeferredTreeRelease
 SourceDeferredTreeAwait SourceDeferredRawFrames SourceDeferredTreeModifyOnly SourceTypedRefModifyProgress
 SourceTypedRefProtocol SourceTypedRefSingleWriter SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerTreeCallerProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition ref(s:SourceSchedulerTreeModifyCaller.State V):=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)).
Definition value(s:SourceSchedulerTreeModifyCaller.State V):=SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))).
Theorem tick hash base gate ds jobs s raw event:
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs s->SourceTypedRefProtocol.tick who(ref s)=Some(raw,event)->exists out,
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out /\ SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs out /\
 ref out=raw /\ SourceSchedulerTreeModifyCaller.control V out=SourceSchedulerTreeModifyCaller.control V s.
Proof.
 intros Valid Tick;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceDeferredTreeRelease.ticked _ who raw event RawValid Tick)as[next[Observe[RawAfter Actual]]].
 set(out:=SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerTreeModifyCaller.shared V s)next)(SourceSchedulerTreeModifyCaller.control V s)).
 assert(Step:SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerTreeModifyCaller.raw.
   - eapply SourceDeferredTreeAwait.tick;[exact Tick|exact Observe].
   - eapply SourceDeferredRawFrames.tree_observed;exact Observe. }
 exists out;split;[exact Step|split;[eapply SourceSchedulerTreeModifyCaller.one;[exact Valid|exact Step]|split]].
 - exact(SourceDeferredTreeAwait.observed_tree _ raw event next Observe).
 - reflexivity.
Qed.
Theorem two hash base gate ds jobs s f:
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s))->
 SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingModify f->exists mid out,
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s mid /\ SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs mid out /\
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr(fst(f(value s)))) /\
 SourceSchedulerTreeModifyCaller.control V out=SourceSchedulerTreeModifyCaller.control V s.
Proof.
 intros Valid Only Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 pose proof(proj1(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold ref in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefModifyProgress.complete SourceTreeCore.Tree SourceDeferredRefCalls.Reply(ref s)who f(value s)(proj1(proj2 RawValid))Only Safe Waiting)
 as[rawMid[rawOut[First[Second Reply]]]].
 destruct(tick hash base gate ds jobs s rawMid SourceTypedRefProtocol.Silent Valid First)as[mid[Step1[MidValid[MidRef MidControl]]]].
 rewrite<-MidRef in Second.
 destruct(tick hash base gate ds jobs mid rawOut _ MidValid Second)as[out[Step2[After[OutRef OutControl]]]].
 exists mid,out;split;[exact Step1|split;[exact Step2|split;[exact After|split]]].
 - rewrite OutRef;exact Reply.
 - rewrite OutControl;exact MidControl.
Qed.
End Payload.
End SourceSchedulerTreeCallerProgress.
Print Assumptions SourceSchedulerTreeCallerProgress.two.
