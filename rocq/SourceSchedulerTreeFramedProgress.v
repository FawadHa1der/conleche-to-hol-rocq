(** A tree callback completes with two actual ticks, preserving the
    inactive count reference and advancing the source critical stage
    exactly once at the physical modify release. *)
From ConLeche Require Import SourceSchedulerTreeModifyCaller SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceDeferredConcurrentRefs SourceDeferredTreeRelease
 SourceDeferredTreeAwait SourceDeferredCountModifyAwait SourceDeferredRawFrames SourceDeferredTreeModifyOnly
 SourceTypedRefModifyProgress SourceTypedRefProtocol SourceTypedRefSingleWriter SourceDeferredCriticalStages
 SourceSchedulerDeferredLock SourceTreeCore SourceDeferredRefCalls SourceSchedulerActorQuiet SourceSchedulerDeferredCallerState.
Unset Implicit Arguments.
Module SourceSchedulerTreeFramedProgress.
Lemma observed_silent s raw out:SourceDeferredConcurrentRefs.observe_tree s raw SourceTypedRefProtocol.Silent=Some out->
 SourceDeferredConcurrentRefs.control out=SourceDeferredConcurrentRefs.control s.
Proof. intro Run;injection Run as Out;subst out;reflexivity. Qed.
Lemma observed_modify s raw who old answer value out:
 SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->
 SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s)=Some(SourceDeferredConcurrentRefs.control out).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Section Payload.
Context(V:Type)(who:nat).
Definition ref(s:SourceSchedulerTreeModifyCaller.State V):=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)).
Definition stage(s:SourceSchedulerTreeModifyCaller.State V):=SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)).
Definition value(s:SourceSchedulerTreeModifyCaller.State V):=SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(stage s)).
Theorem tick hash base gate ds jobs s raw event:
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs s->SourceTypedRefProtocol.tick who(ref s)=Some(raw,event)->exists out,
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V out) /\
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs out /\ ref out=raw /\
 SourceSchedulerTreeModifyCaller.control V out=SourceSchedulerTreeModifyCaller.control V s /\
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s))raw event=
 Some(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V out)).
Proof.
 intros Valid Tick;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceDeferredTreeRelease.ticked _ who raw event RawValid Tick)as[next[Observe[RawAfter Actual]]].
 set(out:=SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerTreeModifyCaller.shared V s)next)(SourceSchedulerTreeModifyCaller.control V s)).
 assert(Step:SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerTreeModifyCaller.raw.
   - eapply SourceDeferredTreeAwait.tick;[exact Tick|exact Observe].
   - eapply SourceDeferredRawFrames.tree_observed;exact Observe. }
 exists out;split;[exact Step|split].
 - split;[intro Impossible;contradiction|intros _].
   unfold SourceSchedulerActorQuiet.countPhase;cbn[SourceSchedulerDeferredCallerState.shared out SourceSchedulerTreeModifyCaller.shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw].
   rewrite(SourceDeferredCountModifyAwait.observed_tree _ raw event next Observe);reflexivity.
 - split;[eapply SourceSchedulerTreeModifyCaller.one;[exact Valid|exact Step]|split].
   + exact(SourceDeferredTreeAwait.observed_tree _ raw event next Observe).
   + split;[reflexivity|exact Observe].
Qed.
Theorem two hash base gate ds jobs s f:
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs s->
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s))->
 SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingModify f->exists mid out,
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s mid /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V mid) /\
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs mid out /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Tree V mid)(SourceSchedulerDeferredCallerState.Tree V out) /\
 SourceSchedulerTreeModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr(fst(f(value s)))) /\
 SourceSchedulerTreeModifyCaller.control V out=SourceSchedulerTreeModifyCaller.control V s /\
 SourceSchedulerDeferredLock.advance who(stage s)=Some(stage out).
Proof.
 intros Valid Only Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 pose proof(proj1(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold ref in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefModifyProgress.complete SourceTreeCore.Tree SourceDeferredRefCalls.Reply(ref s)who f(value s)(proj1(proj2 RawValid))Only Safe Waiting)
 as[rawMid[rawOut[First[Second Reply]]]].
 destruct(tick hash base gate ds jobs s rawMid SourceTypedRefProtocol.Silent Valid First)as[mid[Step1[Frame1[MidValid[MidRef[MidControl Observe1]]]]]].
 rewrite<-MidRef in Second.
 destruct(tick hash base gate ds jobs mid rawOut _ MidValid Second)as[out[Step2[Frame2[After[OutRef[OutControl Observe2]]]]]].
 exists mid,out;split;[exact Step1|split;[exact Frame1|split;[exact Step2|split;[exact Frame2|split;[exact After|split]]]]].
 - rewrite OutRef;exact Reply.
 - split;[rewrite OutControl;exact MidControl|].
   pose proof(observed_silent _ rawMid _ Observe1)as MidStage.
   pose proof(observed_modify _ rawOut who _ _ _ _ Observe2)as Advance.
   change(SourceSchedulerDeferredLock.advance who(stage mid)=Some(stage out))in Advance.
   change(stage mid=stage s)in MidStage;rewrite MidStage in Advance;exact Advance.
Qed.
End Payload.
End SourceSchedulerTreeFramedProgress.
Print Assumptions SourceSchedulerTreeFramedProgress.two.
