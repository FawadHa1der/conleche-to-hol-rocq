(** Count instruction completion executes exactly one critical-section
    transition. Reader draining leaves the critical stage unchanged; the
    writer's actual release advances it once, then resumes its continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerCountFramedProgress SourceSchedulerActorQuiet
 SourceSchedulerCountCallerProgress SourceSchedulerCountModifyCaller SourceSchedulerRawDeferredState
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceTypedRefReaderDrain SourceTypedRefTickRuns
 SourceTypedRefModifyProgress SourceTypedRefProtocol SourceTypedRefSingleWriter SourceTypedRefHistory
 SourceTypedRefThreadFrames SourceDeferredStageCallbacks SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps.
Unset Implicit Arguments.
Module SourceSchedulerCountStageProgress.
Lemma observed_read s raw event out:SourceTypedRefReaderDrain.ReadOnly nat unit event->
 SourceDeferredConcurrentRefs.observe_count s raw event=Some out->SourceDeferredConcurrentRefs.control out=SourceDeferredConcurrentRefs.control s.
Proof. destruct event;cbn[SourceTypedRefReaderDrain.ReadOnly];try contradiction;intros _ Run;injection Run as Out;subst out;reflexivity. Qed.
Lemma observed_modify s raw who old answer value out:
 SourceDeferredConcurrentRefs.observe_count s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->
 SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s)=Some(SourceDeferredConcurrentRefs.control out).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Section Payload.
Context(V:Type)(who:nat).
Definition stage(s:SourceSchedulerCountModifyCaller.State V):=SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)).
Theorem readers hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->SourceTypedRefReaderDrain.ReadEvents nat unit events->forall s,
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->SourceSchedulerCountCallerProgress.ref V s=first->exists out,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\ SourceSchedulerCountCallerProgress.ref V out=last /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s /\ stage out=stage s.
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros Pure s Valid Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Ref|split;reflexivity]]].
 - inversion Pure as[|entry tail Head Tail];subst entry tail;cbn[snd]in Head;rewrite<-Ref in Tick.
   destruct(SourceSchedulerCountFramedProgress.tick V who hash base gate ds jobs s caller middle event Valid Tick)as[mid[Step[Frame[MidValid[MidRef[MidControl Observe]]]]]].
   destruct(IH Tail mid MidValid MidRef)as[out[Trace[After[OutRef[OutControl OutStage]]]]].
   exists out;split;[eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Step|exact Frame|exact Trace]|split;[exact After|split;[exact OutRef|split]]].
   + rewrite OutControl;exact MidControl.
   + rewrite OutStage;unfold stage;eapply observed_read;[exact Head|exact Observe].
Qed.
Theorem pending hash base gate ds jobs s op:
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->
 SourceTypedRefProtocol.threads(SourceSchedulerCountCallerProgress.ref V s)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(SourceSchedulerCountCallerProgress.ref V out)who=SourceTypedRefProtocol.Returned(inr tt) /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s /\
 SourceSchedulerDeferredLock.advance who(stage s)=Some(stage out).
Proof.
 intros Valid Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 pose proof(proj2(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold SourceSchedulerCountCallerProgress.ref in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefReaderDrain.drain nat unit(SourceSchedulerCountCallerProgress.ref V s)who(SourceSchedulerCountModifyCaller.callback op)(SourceSchedulerCountCallerProgress.value V s)(proj1(proj2(proj2 RawValid)))Safe Waiting)
 as[events[rawMid[Drain[Pure[Bound[Cell MidWaiting]]]]]].
 destruct(readers hash base gate ds jobs _ _ _ Drain Pure s Valid eq_refl)as[mid[Prefix[MidValid[MidRef[MidControl MidStage]]]]].
 rewrite<-MidRef in Cell,MidWaiting.
 destruct(SourceTypedRefModifyProgress.ticks nat unit(SourceSchedulerCountCallerProgress.ref V mid)who(SourceSchedulerCountModifyCaller.callback op)(SourceSchedulerCountCallerProgress.value V s)Cell MidWaiting)as[rawHeld[rawOut[First[Second Reply]]]].
 destruct(SourceSchedulerCountFramedProgress.tick V who hash base gate ds jobs mid who rawHeld SourceTypedRefProtocol.Silent MidValid First)as[held[Step1[Frame1[HeldValid[HeldRef[HeldControl Observe1]]]]]].
 rewrite<-HeldRef in Second.
 destruct(SourceSchedulerCountFramedProgress.tick V who hash base gate ds jobs held who rawOut _ HeldValid Second)as[out[Step2[Frame2[After[OutRef[OutControl Observe2]]]]]].
 exists out;split.
 - eapply SourceSchedulerCountFramedProgress.append;[exact Prefix|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Step1|exact Frame1|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Step2|exact Frame2|constructor].
 - split;[exact After|split].
   + rewrite OutRef;destruct op;exact Reply.
   + split;[rewrite OutControl,HeldControl;exact MidControl|].
     pose proof(observed_read _ rawHeld SourceTypedRefProtocol.Silent _ I Observe1)as HeldStage.
     pose proof(observed_modify _ rawOut who _ _ _ _ Observe2)as Advance.
     change(SourceSchedulerDeferredLock.advance who(stage held)=Some(stage out))in Advance.
     change(stage held=stage mid)in HeldStage;rewrite HeldStage,MidStage in Advance;exact Advance.
Qed.
Theorem complete hash base gate ds jobs s op next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Quiet Permit.
 destruct(SourceSchedulerActorQuiet.count_available V who s(SourceSchedulerCountModifyCaller.program op next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op))Quiet)as[raw Call].
 pose proof(SourceSchedulerCountModifyCaller.call V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))op next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerCountModifyCaller.one V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)as Waiting.
 destruct(pending hash base gate ds jobs _ op Started Waiting)as[final[Trace[After[Reply[At Advance]]]]].
 change(SourceSchedulerCountModifyCaller.control V final=SourceSchedulerCountModifyCaller.Pending op next)in At.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerCountModifyCaller.shared V final)next)).
 { eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count_start|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Invoke|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply SourceSchedulerCountFramedProgress.append;[exact Trace|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;eapply SourceSchedulerCountModifyCaller.resume;[exact At|exact Reply]|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count_done;reflexivity|split;[intros _;reflexivity|intro Impossible;contradiction]|constructor]. }
 exists(SourceSchedulerCountModifyCaller.shared V final);split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Advance|exact Run]]].
Qed.
End Payload.
End SourceSchedulerCountStageProgress.
Print Assumptions SourceSchedulerCountStageProgress.complete.
