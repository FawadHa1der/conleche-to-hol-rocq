(** Source preparation only: not yet compiled or kernel accepted.
    Explicit administrative PCs for the deferred-count Get performed while
    nextReady owns the idle mutex. Every transition projects to the existing
    shared queue execution; no accepted invariant or transition is changed.
    The selected read alone is outside the ordinary Free-only read grammar.
    Its exact PC/local link covers dispatch, invocation, pending, retained
    reply and return. Other active callers keep their existing protocol.
    This is a count-read interval, not the whole outer worker wait machine:
    outer stop-false selection, foreign outer-PC scheduling, condition wait,
    wake/reacquire/unlock and recursive StopBegin composition remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCommands
 SourceSchedulerQueueActorPaths SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorCallerProtocol SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerCountReadCaller SourceSchedulerQueueActorCountTicks
 SourceSchedulerActorQuiet SourceSchedulerReadFramedProgress
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceSchedulerDeferredActions SourceSchedulerDeferredLock
 SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts SourceSchedulerMutex
 SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceDeferredCountRelease
 SourceDeferredCountAwait SourceDeferredMutexProjection SourceDeferredTreeAwait
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefAwait
 SourceTypedRefTickRuns SourceTypedRefGetProgress.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module E:=SourceSchedulerQueueActorExecution.
Module C:=SourceSchedulerCountReadCaller.
Module D:=SourceSchedulerDeferredCallerState.
Module P:=SourceDeferredCallerProgram.
Module R:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module M:=SourceSchedulerMutex.
Module T:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module A:=SourceSchedulerQueueActorActiveProtocol.
Module CP:=SourceSchedulerQueueActorCallerProtocol.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IA:=SourceSchedulerIdleMutexActions.
Definition next(value:nat):=P.Return(Some value).
Definition program:=P.ReadCount next.
Inductive Phase:=ReadyRead|DispatchRead|PendingRead|ResumeRead(value:nat)|DoneRead(value:nat).
Definition wanted phase:=match phase with
 |ReadyRead=>Q.Ready program
 |DispatchRead=>Q.Reading(C.Running program)
 |PendingRead=>Q.Reading(C.Pending next)
 |ResumeRead value=>Q.Reading(C.Running(next value))
 |DoneRead value=>Q.Ready(next value)end.
Section Payload.
Context(V:Type)(who:nat).
Record State:=mkState{runtime:Q.State V;phase:Phase}.
Definition mutex q:=K.mutex(N.control(R.raw V(Q.shared V q))).
Definition ref q:=N.count_ref(R.raw V(Q.shared V q)).
Definition Held q:=M.threads(mutex q)who=M.Held.
Definition OtherProtocol q:=forall observer,observer<>who->
 A.Active(Q.actors V q observer)->CP.Valid V observer q.
Definition Invariant hash base gate ds jobs s:=
 Q.Valid V hash base gate ds jobs(runtime s) /\ Q.Quiet V(runtime s) /\
 Held(runtime s) /\ R.transaction V(Q.shared V(runtime s))=None /\
 Q.actors V(runtime s)who=wanted(phase s) /\ OtherProtocol(runtime s).
Definition dispatched q:=Q.select V who q
 (D.Reading V(C.mkState V(Q.shared V q)(C.Running program))).
Definition invoked q raw:=Q.select V who q(D.Reading V(C.invoked V(Q.shared V q)raw next)).
Definition resumed q value:=Q.select V who q
 (D.Reading V(C.mkState V(Q.shared V q)(C.Running(next value)))).
Definition returned q value:=Q.select V who q(D.Ready V(Q.shared V q)(next value)).
Definition enter q:=mkState(SourceSchedulerQueueActorIdleRead.enter V who q)ReadyRead.

(** No transition assumes a completed Get path. The only value-bearing
    transition consumes the physical retained Returned(inl value) reply. *)
Inductive Step:State->State->Prop:=
 |dispatch:forall q,Q.actors V q who=Q.Ready program->
   Step(mkState q ReadyRead)(mkState(dispatched q)DispatchRead)
 |invoke:forall q raw,Q.actors V q who=Q.Reading(C.Running program)->
   H.invoke nat unit who H.Get(ref q)=Some raw->
   Step(mkState q DispatchRead)(mkState(invoked q raw)PendingRead)
 |tick:forall q caller raw event out,Q.actors V q who=Q.Reading(C.Pending next)->
   T.tick caller(ref q)=Some(raw,event)->N.observe_count(E.raw V q)raw event=Some out->
   Step(mkState q PendingRead)(mkState(E.refresh V q out)PendingRead)
 |resume:forall q value,Q.actors V q who=Q.Reading(C.Pending next)->
   T.threads(ref q)who=T.Returned(inl value)->
   Step(mkState q PendingRead)(mkState(resumed q value)(ResumeRead value))
 |finish:forall q value,Q.actors V q who=Q.Reading(C.Running(next value))->
   Step(mkState q(ResumeRead value))(mkState(returned q value)(DoneRead value)).

Theorem actual hash base gate ds jobs before after:
 Step before after->
 E.Step V hash base gate ds jobs(runtime before)(runtime after).
Proof.
 intro Run;destruct Run as[q At|q raw At Call|q caller raw event out At Tick Observe|q value At Reply|q value At];cbn[runtime].
 - unfold dispatched;apply E.command;apply SourceSchedulerQueueActorCommands.pure.
   + unfold Q.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.read_start.
   + rewrite Q.shared_caller;reflexivity.
 - unfold invoked;apply E.command;unfold Q.caller;rewrite At.
   eapply SourceSchedulerQueueActorCommands.read;[reflexivity|exact Call].
 - eapply E.count_tick;[exact Tick|exact Observe].
 - unfold resumed;apply E.command;apply SourceSchedulerQueueActorCommands.pure.
   + unfold Q.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.read.
     eapply C.resume;[reflexivity|exact Reply].
   + rewrite Q.shared_caller;reflexivity.
 - unfold returned;apply E.command;apply SourceSchedulerQueueActorCommands.pure.
   + unfold Q.caller;rewrite At;apply SourceSchedulerDeferredCallerSteps.read_done;reflexivity.
   + rewrite Q.shared_caller;reflexivity.
Qed.
Theorem local_after before after:
 Step before after->Q.actors V(runtime after)who=wanted(phase after).
Proof.
 intro Run;destruct Run as[q At|q raw At Call|q caller raw event out At Tick Observe|q value At Reply|q value At];cbn[runtime phase wanted].
 - unfold dispatched;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - unfold invoked;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - exact At.
 - unfold resumed;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
 - unfold returned;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity.
Qed.
Theorem other_local before after:
 Step before after->forall observer,observer<>who->
 Q.actors V(runtime after)observer=Q.actors V(runtime before)observer.
Proof.
 intro Run;destruct Run;intros observer Different;cbn[runtime].
 - unfold dispatched;apply SourceSchedulerQueueActorPaths.other;exact Different.
 - unfold invoked;apply SourceSchedulerQueueActorPaths.other;exact Different.
 - reflexivity.
 - unfold resumed;apply SourceSchedulerQueueActorPaths.other;exact Different.
 - unfold returned;apply SourceSchedulerQueueActorPaths.other;exact Different.
Qed.
Theorem stable before after:
 Step before after->SourceSchedulerReadFramedProgress.Stable V
 (Q.shared V(runtime before))(Q.shared V(runtime after)).
Proof.
 intro Run;destruct Run as[q At|q raw At Call|q caller raw event out At Tick Observe|q value At Reply|q value At];
 cbn[runtime];try(repeat split;reflexivity).
 split;[exact(SourceDeferredMutexProjection.count_observed _ raw event out Observe)|].
 split;[reflexivity|split;[reflexivity|exact(SourceDeferredTreeAwait.observed_count _ raw event out Observe)]].
Qed.
Theorem one hash base gate ds jobs before after:
 Step before after->Invariant hash base gate ds jobs before->
 Invariant hash base gate ds jobs after.
Proof.
 intros Run[Good[Quiet[Hold[Idle[At Others]]]]].
 pose proof(actual hash base gate ds jobs before after Run)as Actual.
 destruct(E.one V hash base gate ds jobs _ _ Actual Good Quiet)as[After[AfterQuiet Physical]].
 destruct(stable before after Run)as[Mutex[Route[Transaction Tree]]].
 split;[exact After|split;[exact AfterQuiet|split]].
 - unfold Held,mutex in *;rewrite Mutex;exact Hold.
 - split;[rewrite Transaction;exact Idle|split;[exact(local_after before after Run)|]].
   intros observer Different Active.
   rewrite(other_local before after Run observer Different)in Active.
   eapply CP.one;[exact Actual|exact(Others observer Different Active)].
Qed.
Theorem owner hash base gate ds jobs s:Invariant hash base gate ds jobs s->
 M.owner(mutex(runtime s))=Some who.
Proof.
 intros[Good[Quiet[Hold Rest]]].
 pose proof(Q.shared_valid V hash base gate ds jobs(runtime s)Good)as Shared.
 pose proof(proj1(proj1(proj1(proj2 Shared))))as MutexValid.
 exact(proj2(MutexValid who)Hold).
Qed.
Theorem inactive hash base gate ds jobs s:Invariant hash base gate ds jobs s->
 K.active(N.control(R.raw V(Q.shared V(runtime s))))=None.
Proof.
 intros[Good[Quiet[Hold[Idle Rest]]]].
 pose proof(Q.shared_valid V hash base gate ds jobs(runtime s)Good)as Shared.
 destruct Shared as[Routing[Raw Related]];unfold R.Related in Related;rewrite Idle in Related;exact(proj1 Related).
Qed.
Theorem pending_fit hash base gate ds jobs q:
 Invariant hash base gate ds jobs(mkState q PendingRead)->
 SourceTypedRefAwait.Fits nat unit(SourceTypedRefAwait.Get nat unit)(T.threads(ref q)who).
Proof.
 intros[Good[Quiet[Hold[Idle[At Others]]]]].
 pose proof(Good who)as Selected;unfold Q.caller in Selected;rewrite At in Selected;exact(proj2 Selected).
Qed.
Theorem returned_protocol hash base gate ds jobs q value:
 Invariant hash base gate ds jobs(mkState q(DoneRead value))->A.Valid V q.
Proof.
 intros[Good[Quiet[Hold[Idle[At Others]]]]]observer Active.
 destruct(Nat.eq_dec observer who)as[Same|Different].
 - subst observer;change(Q.actors V q who=Q.Ready(next value))in At;rewrite At in Active;contradiction.
 - exact(Others observer Different Active).
Qed.

Theorem entered hash base gate ds jobs q answer:
 Q.Valid V hash base gate ds jobs q->Q.Quiet V q->A.Valid V q->
 Q.actors V q who=Q.Ready(P.Return answer)->Held q->R.transaction V(Q.shared V q)=None->
 Invariant hash base gate ds jobs(enter q).
Proof.
 intros Good Quiet Protocol At Hold Idle;split.
 - exact(SourceSchedulerQueueActorIdleRead.valid V who q hash base gate ds jobs Good).
 - split;[exact(SourceSchedulerQueueActorIdleRead.quiet V who q answer At Quiet)|split;[exact Hold|split;[exact Idle|split]]].
   + exact(SourceSchedulerQueueActorIdleRead.selected V who q).
   + intros observer Different Active;unfold CP.Valid;cbn[enter runtime] in Active|-*.
     rewrite SourceSchedulerQueueActorIdleRead.other by exact Different.
     apply Protocol;rewrite SourceSchedulerQueueActorIdleRead.other_local in Active by exact Different;exact Active.
Qed.
(** Acquisition is a real primitive result, not an unowned-mutex premise.
    No active transaction and ownership are derived from that result and
    the existing global invariant. Selecting this read after the source's
    false-stop branch remains an outer-machine obligation. *)
Theorem acquired_entry hash base gate ds jobs q answer acquired:
 Q.Valid V hash base gate ds jobs q->Q.Quiet V q->A.Valid V q->
 Q.actors V q who=Q.Ready(P.Return answer)->M.acquire who(mutex q)=Some acquired->
 Invariant hash base gate ds jobs(enter(IM.apply_mutex V q acquired)).
Proof.
 intros Good Quiet Protocol At Acquire.
 destruct(IM.preserved V IA.Acquire who q acquired answer hash base gate ds jobs Good Quiet At I Acquire)as[After AfterQuiet].
 pose proof(SourceSchedulerIdleMutexFacts.before_acquire V hash base gate ds jobs(Q.shared V q)who acquired
  (Q.shared_valid V hash base gate ds jobs q Good)Acquire)as[Inactive NoTransaction].
 apply entered with(answer:=answer);[exact After|exact AfterQuiet| |exact At| |].
 - eapply A.idle with(operation:=IA.Acquire)(who:=who)(answer:=answer);[exact At|exact Acquire|exact Protocol].
 - change(M.threads acquired who=M.Held);exact(proj2(proj2(SourceSchedulerIdleMutexFacts.acquired who(mutex q)acquired Acquire))).
 - exact NoTransaction.
Qed.

Inductive Runs:nat->State->State->Prop:=
 |done:forall s,Runs 0 s s
 |more:forall n before middle after,Step before middle->
   Runs n middle after->Runs(S n)before after.
Theorem append n before middle m after:
 Runs n before middle->Runs m middle after->
 Runs(n+m)before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|cbn;eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem preserved hash base gate ds jobs n before after:
 Runs n before after->Invariant hash base gate ds jobs before->Invariant hash base gate ds jobs after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem projection hash base gate ds jobs n before after:
 Runs n before after->E.Runs V hash base gate ds jobs(runtime before)(runtime after).
Proof. intro Run;induction Run;[constructor|eapply E.more;[eapply actual;exact H|exact IHRun]]. Qed.
Theorem stable_history n before after:
 Runs n before after->SourceSchedulerReadFramedProgress.Stable V
 (Q.shared V(runtime before))(Q.shared V(runtime after)).
Proof.
 intro Run;induction Run;[apply SourceSchedulerReadFramedProgress.stable_refl|].
 eapply SourceSchedulerReadFramedProgress.stable_trans;[eapply stable;exact H|exact IHRun].
Qed.
Theorem other_history n before after:
 Runs n before after->forall observer,observer<>who->
 Q.actors V(runtime after)observer=Q.actors V(runtime before)observer.
Proof.
 intro Run;induction Run;intros observer Different;[reflexivity|].
 rewrite IHRun by exact Different;eapply other_local;[exact H|exact Different].
Qed.

Theorem start hash base gate ds jobs q:Invariant hash base gate ds jobs(mkState q ReadyRead)->exists out,
 Runs 2(mkState q ReadyRead)(mkState out PendingRead) /\
 Invariant hash base gate ds jobs(mkState out PendingRead) /\ T.threads(ref out)who=T.WaitingGet.
Proof.
 intro Before;pose proof Before as[Good[Quiet[Hold[Idle[At Others]]]]].
 pose proof(Quiet who)as Available;unfold Q.caller in Available;rewrite At in Available.
 destruct(SourceSchedulerActorQuiet.count_available V who(Q.shared V q)program H.Get Available)as[raw Call].
 set(mid:=dispatched q);set(out:=invoked mid raw).
 assert(First:Step(mkState q ReadyRead)(mkState mid DispatchRead)).
 { apply dispatch;exact At. }
 assert(Second:Step(mkState mid DispatchRead)(mkState out PendingRead)).
 { apply invoke;[unfold mid,dispatched;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity|exact Call]. }
 assert(Run:Runs 2(mkState q ReadyRead)(mkState out PendingRead)).
 { eapply more;[exact First|eapply more;[exact Second|constructor]]. }
 exists out;split;[exact Run|split;[eapply preserved;[exact Run|exact Before]|]].
 exact(SourceTypedRefThreadFrames.invoke_owner nat unit(ref q)who H.Get raw Call).
Qed.
Theorem tickable hash base gate ds jobs q caller raw event:
 Invariant hash base gate ds jobs(mkState q PendingRead)->T.tick caller(ref q)=Some(raw,event)->exists out,
 Step(mkState q PendingRead)(mkState out PendingRead) /\
 Invariant hash base gate ds jobs(mkState out PendingRead) /\ ref out=raw.
Proof.
 intros Before Tick;pose proof Before as[Good[Quiet[Hold[Idle[At Others]]]]].
 pose proof(Q.shared_valid V hash base gate ds jobs q Good)as Shared.
 destruct(SourceDeferredCountRelease.ticked(E.raw V q)caller raw event(proj1(proj2 Shared))Tick)
  as[nextRaw[Observe[RawAfter Advanced]]].
 set(out:=E.refresh V q nextRaw).
 assert(Actual:Step(mkState q PendingRead)(mkState out PendingRead)).
 { eapply tick;[exact At|exact Tick|exact Observe]. }
 exists out;split;[exact Actual|split;[eapply one;[exact Actual|exact Before]|]].
 exact(SourceDeferredCountAwait.observed_count(E.raw V q)raw event nextRaw Observe).
Qed.
Theorem ticks hash base gate ds jobs first events last:
 SourceTypedRefTickRuns.Runs nat unit first events last->forall q,
 Invariant hash base gate ds jobs(mkState q PendingRead)->ref q=first->exists out,
 Runs(length events)(mkState q PendingRead)(mkState out PendingRead) /\
 Invariant hash base gate ds jobs(mkState out PendingRead) /\ ref out=last.
Proof.
 intro Trace;induction Trace as[first|first caller event middle events last Tick Rest IH];intros q Before Ref.
 - exists q;split;[constructor|split;assumption].
 - rewrite<-Ref in Tick.
   destruct(tickable hash base gate ds jobs q caller middle event Before Tick)as[mid[First[MidGood MidRef]]].
   destruct(IH mid MidGood MidRef)as[out[Tail[After OutRef]]].
   exists out;split;[cbn;eapply more;[exact First|exact Tail]|split;assumption].
Qed.
Theorem finish_read hash base gate ds jobs q value:
 Invariant hash base gate ds jobs(mkState q PendingRead)->T.threads(ref q)who=T.Returned(inl value)->exists out,
 Runs 2(mkState q PendingRead)(mkState out(DoneRead value)) /\
 Invariant hash base gate ds jobs(mkState out(DoneRead value)) /\ ref out=ref q.
Proof.
 intros Before Reply;pose proof Before as[Good[Quiet[Hold[Idle[At Others]]]]].
 set(mid:=resumed q value);set(out:=returned mid value).
 assert(First:Step(mkState q PendingRead)(mkState mid(ResumeRead value))).
 { apply resume;[exact At|exact Reply]. }
 assert(Second:Step(mkState mid(ResumeRead value))(mkState out(DoneRead value))).
 { apply finish;unfold mid,resumed;rewrite SourceSchedulerQueueActorPaths.selected;reflexivity. }
 assert(Run:Runs 2(mkState q PendingRead)(mkState out(DoneRead value))).
 { eapply more;[exact First|eapply more;[exact Second|constructor]]. }
 exists out;split;[exact Run|split;[eapply preserved;[exact Run|exact Before]|reflexivity]].
Qed.
(** Finite-schedule existence, including real foreign reference-holder ticks.
    No fairness, arbitrary outer interleaving, native identity or whole-worker
    termination follows. The source branch receives the retained read value. *)
Theorem complete hash base gate ds jobs q:
 Invariant hash base gate ds jobs(mkState q ReadyRead)->exists n out value,
 n<=9 /\ Runs n(mkState q ReadyRead)(mkState out(DoneRead value)) /\
 Invariant hash base gate ds jobs(mkState out(DoneRead value)) /\
 T.threads(ref out)who=T.Returned(inl value) /\
 E.Runs V hash base gate ds jobs q out /\
 SourceSchedulerReadFramedProgress.Stable V(Q.shared V q)(Q.shared V out) /\
 (forall observer,observer<>who->Q.actors V out observer=Q.actors V q observer).
Proof.
 intro Before.
 destruct(start hash base gate ds jobs q Before)as[begun[Prefix[Started Waiting]]].
 pose proof(proj1 Started)as Good.
 pose proof(Q.shared_valid V hash base gate ds jobs begun Good)as Shared.
 pose proof(proj1(proj2 Shared))as RawGood.
 destruct(SourceTypedRefGetProgress.complete nat unit(ref begun)who
  (SourceSchedulerQueueActorCountTicks.value V begun)(proj1(proj2(proj2 RawGood)))Waiting)
  as[events[last[value[Trace[Bound Reply]]]]].
 destruct(ticks hash base gate ds jobs _ _ _ Trace begun Started eq_refl)as[ready[Ticks[Ready Ref]]].
 assert(Retained:T.threads(ref ready)who=T.Returned(inl value))by(rewrite Ref;exact Reply).
 destruct(finish_read hash base gate ds jobs ready value Ready Retained)as[out[Suffix[After SameRef]]].
 assert(Run:Runs(2+length events+2)(mkState q ReadyRead)(mkState out(DoneRead value))).
 { eapply append;[eapply append;[exact Prefix|exact Ticks]|exact Suffix]. }
 exists(2+length events+2),out,value;split;[lia|split;[exact Run|split;[exact After|split]]].
 - rewrite SameRef;exact Retained.
 - split;[exact(projection hash base gate ds jobs _ _ _ Run)|split].
   + exact(stable_history _ _ _ Run).
   + exact(other_history _ _ _ Run).
Qed.
End Payload.
End SourceSchedulerQueueActorHeldReadPhases.
Print Assumptions SourceSchedulerQueueActorHeldReadPhases.acquired_entry.
Print Assumptions SourceSchedulerQueueActorHeldReadPhases.one.
Print Assumptions SourceSchedulerQueueActorHeldReadPhases.returned_protocol.
Print Assumptions SourceSchedulerQueueActorHeldReadPhases.complete.
