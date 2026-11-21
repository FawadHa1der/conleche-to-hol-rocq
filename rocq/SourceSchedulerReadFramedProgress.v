(** A source count get completes through actual reference ticks even if
    another reader or writer holds the cell. Its retained read value drives
    the original continuation, and the inactive tree reference is preserved. *)
From ConLeche Require Import SourceSchedulerActorQuiet SourceSchedulerCountFramedProgress
 SourceSchedulerCountReadCaller SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceDeferredConcurrentRefs SourceDeferredCountRelease SourceDeferredCountAwait SourceDeferredTreeAwait
 SourceDeferredRawFrames SourceDeferredMutexProjection SourceTypedRefGetProgress SourceTypedRefTickRuns SourceTypedRefProtocol
 SourceTypedRefHistory SourceTypedRefThreadFrames SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerReadFramedProgress.
Section Payload.
Context(V:Type)(who:nat).
Definition Stable(s out:SourceSchedulerRawDeferredState.State V):=
 SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out))=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)) /\
 SourceSchedulerRawDeferredState.routing V out=SourceSchedulerRawDeferredState.routing V s /\
 SourceSchedulerRawDeferredState.transaction V out=SourceSchedulerRawDeferredState.transaction V s /\
 SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s).
Lemma stable_refl s:Stable s s.
Proof. repeat split;reflexivity. Qed.
Lemma stable_trans s mid out:Stable s mid->Stable mid out->Stable s out.
Proof. intros[A[B[C D]]][E[F[G H]]];split;[rewrite E;exact A|split;[rewrite F;exact B|split;[rewrite G;exact C|rewrite H;exact D]]]. Qed.
Definition ref(s:SourceSchedulerCountReadCaller.State V):=SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountReadCaller.shared V s)).
Definition value(s:SourceSchedulerCountReadCaller.State V):=SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountReadCaller.shared V s)))).
Theorem tick hash base gate ds jobs s caller raw event:
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs s->SourceTypedRefProtocol.tick caller(ref s)=Some(raw,event)->exists out,
 SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out /\
 SourceSchedulerActorQuiet.Frame V who(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Reading V out) /\
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs out /\ ref out=raw /\
 SourceSchedulerCountReadCaller.control V out=SourceSchedulerCountReadCaller.control V s /\
 Stable(SourceSchedulerCountReadCaller.shared V s)(SourceSchedulerCountReadCaller.shared V out).
Proof.
 intros Valid Tick;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceDeferredCountRelease.ticked _ caller raw event RawValid Tick)as[next[Observe[RawAfter Actual]]].
 set(out:=SourceSchedulerCountReadCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerCountReadCaller.shared V s)next)(SourceSchedulerCountReadCaller.control V s)).
 assert(Step:SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out).
 { apply SourceSchedulerCountReadCaller.raw.
   - eapply SourceDeferredCountAwait.tick;[exact Tick|exact Observe].
   - eapply SourceDeferredRawFrames.count_observed;exact Observe. }
 exists out;split;[exact Step|split].
 - split;[intros _|intro Impossible;contradiction].
   unfold SourceSchedulerActorQuiet.treePhase;cbn[SourceSchedulerDeferredCallerState.shared out SourceSchedulerCountReadCaller.shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw].
   rewrite(SourceDeferredTreeAwait.observed_count _ raw event next Observe);reflexivity.
 - split;[eapply SourceSchedulerCountReadCaller.one;[exact Valid|exact Step]|split].
   + exact(SourceDeferredCountAwait.observed_count _ raw event next Observe).
   + split;[reflexivity|split].
     * exact(SourceDeferredMutexProjection.count_observed _ raw event next Observe).
     * split;[reflexivity|split;[reflexivity|exact(SourceDeferredTreeAwait.observed_count _ raw event next Observe)]].
Qed.
Theorem history hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->forall s,
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs s->ref s=first->exists out,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Reading V out) /\
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs out /\ ref out=last /\
 SourceSchedulerCountReadCaller.control V out=SourceSchedulerCountReadCaller.control V s /\
 Stable(SourceSchedulerCountReadCaller.shared V s)(SourceSchedulerCountReadCaller.shared V out).
Proof.
 intro Run;induction Run as[first|first caller event middle events last Tick Rest IH];intros s Valid Ref.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Ref|split;[reflexivity|apply stable_refl]]]].
 - rewrite<-Ref in Tick.
   destruct(tick hash base gate ds jobs s caller middle event Valid Tick)as[mid[Step[Frame[MidValid[MidRef[MidControl MidStable]]]]]].
   destruct(IH mid MidValid MidRef)as[out[Tail[After[OutRef[OutControl OutStable]]]]].
   exists out;split;[eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.read;exact Step|exact Frame|exact Tail]|split;[exact After|split;[exact OutRef|split;[rewrite OutControl;exact MidControl|eapply stable_trans;[exact MidStable|exact OutStable]]]]].
Qed.
Theorem pending hash base gate ds jobs s:
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs s->SourceTypedRefProtocol.threads(ref s)who=SourceTypedRefProtocol.WaitingGet->exists out result,
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Reading V s)(SourceSchedulerDeferredCallerState.Reading V out) /\
 SourceSchedulerCountReadCaller.Valid V who hash base gate ds jobs out /\
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inl result) /\
 SourceSchedulerCountReadCaller.control V out=SourceSchedulerCountReadCaller.control V s /\
 Stable(SourceSchedulerCountReadCaller.shared V s)(SourceSchedulerCountReadCaller.shared V out).
Proof.
 intros Valid Waiting;pose proof(proj1(proj2(proj1 Valid)))as RawValid.
 destruct(SourceTypedRefGetProgress.complete nat unit(ref s)who(value s)(proj1(proj2(proj2 RawValid)))Waiting)as[events[last[result[Run[Bound Reply]]]]].
 destruct(history hash base gate ds jobs _ _ _ Run s Valid eq_refl)as[out[Trace[After[OutRef[OutControl StableOut]]]]].
 exists out,result;split;[exact Trace|split;[exact After|split;[rewrite OutRef;exact Reply|split;assumption]]].
Qed.
Theorem complete hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.ReadCount next))->exists out result,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(next result)) /\
 Stable s out /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.ReadCount next))(SourceSchedulerDeferredCallerState.Ready V out(next result)).
Proof.
 intros Valid Quiet.
 destruct(SourceSchedulerActorQuiet.count_available V who s(SourceDeferredCallerProgram.ReadCount next)SourceTypedRefHistory.Get Quiet)as[raw Call].
 pose proof(SourceSchedulerCountReadCaller.call V who hash base gate ds jobs(SourceSchedulerCountReadCaller.mkState V s(SourceSchedulerCountReadCaller.Running(SourceDeferredCallerProgram.ReadCount next)))next raw eq_refl Call)as Invoke.
 pose proof(SourceSchedulerCountReadCaller.one V who hash base gate ds jobs(SourceSchedulerCountReadCaller.mkState V s(SourceSchedulerCountReadCaller.Running(SourceDeferredCallerProgram.ReadCount next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)as Waiting.
 destruct(pending hash base gate ds jobs _ Started Waiting)as[final[result[Trace[After[Reply[At StableOut]]]]]].
 change(SourceSchedulerCountReadCaller.control V final=SourceSchedulerCountReadCaller.Pending next)in At.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.ReadCount next))(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerCountReadCaller.shared V final)(next result))).
 { eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.read_start|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.read;exact Invoke|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply SourceSchedulerCountFramedProgress.append;[exact Trace|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.read;eapply SourceSchedulerCountReadCaller.resume;[exact At|exact Reply]|split;[intros _;reflexivity|intro Impossible;contradiction]|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.read_done;reflexivity|split;[intros _;reflexivity|intro Impossible;contradiction]|constructor]. }
 exists(SourceSchedulerCountReadCaller.shared V final),result;split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact StableOut|exact Run]]].
Qed.
End Payload.
End SourceSchedulerReadFramedProgress.
Print Assumptions SourceSchedulerReadFramedProgress.complete.
