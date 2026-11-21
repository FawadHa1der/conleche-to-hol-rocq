(** Constructive count completion preserves the other reference and the
    caller's inactive-reference invariant. Its frame is proved from actual
    count observations, including any reader needed to release the cell. *)
From ConLeche Require Import SourceSchedulerActorQuiet SourceSchedulerCountCallerProgress
 SourceSchedulerCountModifyCaller SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceDeferredConcurrentRefs SourceDeferredCountRelease SourceDeferredCountModifyAwait SourceDeferredTreeAwait
 SourceDeferredRawFrames SourceTypedRefReadersProgress SourceTypedRefTickRuns SourceTypedRefProtocol
 SourceTypedRefSingleWriter SourceTypedRefHistory SourceTypedRefThreadFrames SourceDeferredStageCallbacks
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps.
Unset Implicit Arguments.
Module SourceSchedulerCountFramedProgress.
Section Payload.
Context(V:Type)(who:nat).
Theorem tick hash base gate ds jobs s caller raw event:
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->
 SourceTypedRefProtocol.tick caller(SourceSchedulerCountCallerProgress.ref V s)=Some(raw,event)->exists out,
 SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceSchedulerCountCallerProgress.ref V out=raw /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s /\
 SourceDeferredConcurrentRefs.observe_count(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s))raw event=
 Some(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V out)).
Proof.
 intros Valid Tick;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceDeferredCountRelease.ticked _ caller raw event RawValid Tick)as[next[Observe[RawAfter Actual]]].
 set(out:=SourceSchedulerCountModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerCountModifyCaller.shared V s)next)(SourceSchedulerCountModifyCaller.control V s)).
 assert(Step:SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerCountModifyCaller.raw.
   - eapply SourceDeferredCountModifyAwait.tick;[exact Tick|exact Observe].
   - eapply SourceDeferredRawFrames.count_observed;exact Observe. }
 exists out;split;[exact Step|split].
 - split;[intros _|intro Impossible;contradiction].
   unfold SourceSchedulerActorQuiet.treePhase;cbn[SourceSchedulerDeferredCallerState.shared out SourceSchedulerCountModifyCaller.shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw].
   rewrite(SourceDeferredTreeAwait.observed_count _ raw event next Observe);reflexivity.
 - split;[eapply SourceSchedulerCountModifyCaller.one;[exact Valid|exact Step]|split].
   + exact(SourceDeferredCountModifyAwait.observed_count _ raw event next Observe).
   + split;[reflexivity|exact Observe].
Qed.
Theorem history hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->forall s,
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->SourceSchedulerCountCallerProgress.ref V s=first->exists out,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\ SourceSchedulerCountCallerProgress.ref V out=last /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s.
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros s Valid Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Ref|reflexivity]]].
 - rewrite<-Ref in Tick.
   destruct(tick hash base gate ds jobs s caller middle event Valid Tick)as[mid[Step[Frame[MidValid[MidRef[MidControl Observe]]]]]].
   destruct(IH mid MidValid MidRef)as[out[Tail[After[OutRef OutControl]]]].
   exists out;split;[eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Step|exact Frame|exact Tail]|split;[exact After|split;[exact OutRef|rewrite OutControl;exact MidControl]]].
Qed.
Theorem pending hash base gate ds jobs s op:
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs s->
 SourceTypedRefProtocol.threads(SourceSchedulerCountCallerProgress.ref V s)who=SourceTypedRefProtocol.WaitingModify(SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Counting V s)(SourceSchedulerDeferredCallerState.Counting V out) /\
 SourceSchedulerCountModifyCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(SourceSchedulerCountCallerProgress.ref V out)who=SourceTypedRefProtocol.Returned(inr tt) /\
 SourceSchedulerCountModifyCaller.control V out=SourceSchedulerCountModifyCaller.control V s.
Proof.
 intros Valid Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 pose proof(proj2(proj2(proj2(proj2 RawValid))))as Safe.
 pose proof(Safe who)as Permit;unfold SourceSchedulerCountCallerProgress.ref in Waiting;rewrite Waiting in Permit;cbn[SourceTypedRefSingleWriter.SafePhase]in Permit;rewrite Permit in Safe.
 destruct(SourceTypedRefReadersProgress.complete nat unit(SourceSchedulerCountCallerProgress.ref V s)who(SourceSchedulerCountModifyCaller.callback op)(SourceSchedulerCountCallerProgress.value V s)(proj1(proj2(proj2 RawValid)))Safe Waiting)
 as[events[last[Run[Bound Reply]]]].
 destruct(history hash base gate ds jobs _ _ _ Run s Valid eq_refl)as[out[Trace[After[OutRef OutControl]]]].
 exists out;split;[exact Trace|split;[exact After|split;[|exact OutControl]]].
 rewrite OutRef;destruct op;exact Reply.
Qed.
Lemma append hash base gate ds jobs s mid out:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs s mid->
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs mid out->
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerActorQuiet.more;[exact H|exact H0|apply IHRun;exact Tail]]. Qed.
Theorem complete hash base gate ds jobs s op next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Quiet Permit.
 destruct(SourceSchedulerActorQuiet.count_available V who s(SourceSchedulerCountModifyCaller.program op next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op))Quiet)as[raw Call].
 pose proof(SourceSchedulerCountModifyCaller.call V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))op next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerCountModifyCaller.one V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)as Waiting.
 destruct(pending hash base gate ds jobs _ op Started Waiting)as[final[Trace[After[Reply At]]]].
 change(SourceSchedulerCountModifyCaller.control V final=SourceSchedulerCountModifyCaller.Pending op next)in At.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerCountModifyCaller.shared V final)next)).
 { eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count_start|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Invoke|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply append;[exact Trace|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count;eapply SourceSchedulerCountModifyCaller.resume;[exact At|exact Reply]|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.count_done;reflexivity|split;[intros _;reflexivity|intro Impossible;contradiction]|constructor]. }
 exists(SourceSchedulerCountModifyCaller.shared V final);split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|exact Run]].
Qed.
End Payload.
End SourceSchedulerCountFramedProgress.
Print Assumptions SourceSchedulerCountFramedProgress.complete.
