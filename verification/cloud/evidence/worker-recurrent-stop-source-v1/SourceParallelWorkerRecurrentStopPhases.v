(** Source preparation only: not compiled or kernel accepted.
    ParInstall.nextReady 565 recurs after unlock and 552 performs a NEW
    stop.get. Embed only the wait-resume StopAgain boundary into fresh
    overlay control on the SAME W.State. Invoke/ticks are actual reference
    operations; the branch consumes their new retained reply. The old
    WorkerPC remains WaitBoundary: no old W.Step recurrence is asserted.
    Erase invoke/ticks in the literal control projection and emit ReadStop
    only at the branch. No current-value claim under arbitrary interference,
    foreign outer-PC placement, pop completion, fairness or native identity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine
 SourceParallelWorkerStopAvailability SourceParallelWorkerQueueMutexAvailability
 SourceParallelWorkerWaitEntryPhases SourceParallelWorkerHeldCountContinuation
 SourceParallelWorkerCountDecision SourceParallelWorkerWaitResumePhases
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorState
 SourceSchedulerMutex SourceDeferredCallerProgram
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall SourceTypedRefTickRuns
 SourceParallelRuntimeMachine SourceParallelRuntimeReferences SourceSchedulerNextReadyControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerRecurrentStopPhases.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module F:=SourceParallelWorkerHeldCountContinuation.
Module D:=SourceParallelWorkerCountDecision.
Module Z:=SourceParallelWorkerWaitResumePhases.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module G:=SourceTypedRefGetCall.
Module T:=SourceTypedRefTickRuns.
Module NC:=SourceSchedulerNextReadyControl.
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive Phase:=StopBegin|StopPending|ReturnedNone|PopBegin.
Record State:=state{runtime:W.State;phase:Phase}.
Definition embed(s:Z.State):option State:=match Z.phase s with
 |Z.StopAgain=>Some(state(Z.runtime s)StopBegin)|_=>None end.
Definition branch s(answer:bool):=state s(if answer then ReturnedNone else PopBegin).
Definition control low high pc:=NC.mkState low high(match pc with
 |StopBegin|StopPending=>NC.Stop|ReturnedNone=>NC.Returned None|PopBegin=>NC.Pop end).
Definition Frames before after:=
 W.caller after=W.caller before /\ W.workers after=W.workers before /\
 W.origins after=W.origins before /\ W.drainRef after=W.drainRef before /\
 W.mainPC after=W.mainPC before /\
 C.live W.Value(W.common after)=C.live W.Value(W.common before) /\
 C.self W.Value(W.common after)=C.self W.Value(W.common before) /\
 C.counters W.Value(W.common after)=C.counters W.Value(W.common before).
Lemma stop_frames s raw:Frames s(E.with_stop s raw).
Proof. repeat split;reflexivity. Qed.
Lemma stop_mutex s raw:B.mutex(E.with_stop s raw)=B.mutex s.
Proof. reflexivity. Qed.
Lemma stop_count s raw:B.count_reference(E.with_stop s raw)=B.count_reference s.
Proof. reflexivity. Qed.
Lemma stop_resources who hash base gate ds jobs s pc raw:
 Z.Valid who hash base gate ds jobs s pc->Z.Valid who hash base gate ds jobs(E.with_stop s raw)pc.
Proof. exact(fun Before=>Before). Qed.

Section Selected.
Variable who:nat.
Inductive Step:State->option NC.Event->State->Prop:=
 |invoke:forall s raw,H.invoke bool unit who H.Get(S.reference s)=Some raw->
   Step(state s StopBegin)None(state(E.with_stop s raw)StopPending)
 |tick:forall s actor raw event,P.tick actor(S.reference s)=Some(raw,event)->
   Step(state s StopPending)None(state(E.with_stop s raw)StopPending)
 |reply:forall s answer,P.threads(S.reference s)who=P.Returned(inl answer)->
   Step(state s StopPending)(Some(NC.ReadStop answer))(branch s answer).
Inductive Runs:nat->State->State->Prop:=
 |done:forall s,Runs 0 s s
 |more:forall n before event middle after,Step before event middle->
   Runs n middle after->Runs(S n)before after.
Theorem append n before middle m after:Runs n before middle->Runs m middle after->Runs(n+m)before after.
Proof.
 intro Run;induction Run as[s|n s event middle out First Rest IH];intro Tail;
 [exact Tail|cbn;eapply more;[exact First|apply IH;exact Tail]].
Qed.
Theorem ticks raw events out:T.Runs bool unit raw events out->forall s,S.reference s=raw->
 Runs(length events)(state s StopPending)(state(E.with_stop s out)StopPending).
Proof.
 intro Run;induction Run as[raw|raw actor event mid events out First Rest IH];intros s Ref.
 - rewrite<-Ref,E.stop_same;constructor.
 - cbn;eapply more.
   + eapply tick;rewrite Ref;exact First.
   + rewrite<-(E.stop_twice s mid out);apply IH;reflexivity.
Qed.
Theorem control_step n low high before event after:Step before event after->
 match event with
 |None=>control low high(phase before)=control low high(phase after)
 |Some observed=>NC.advance n(control low high(phase before))observed=
   Some(control low high(phase after)) end.
Proof.
 intro Run;destruct Run as[s raw Invoke|s actor raw observed Tick|s answer Reply];
 [reflexivity|reflexivity|destruct answer;reflexivity].
Qed.
Theorem frames before event after:Step before event after->Frames(runtime before)(runtime after).
Proof.
 intro Run;destruct Run as[s raw Invoke|s actor raw observed Tick|s answer Reply];
 [apply stop_frames|apply stop_frames|destruct answer;repeat split;reflexivity].
Qed.
Theorem stopagain_entry s:embed(Z.state s Z.StopAgain)=Some(state s StopBegin).
Proof. reflexivity. Qed.

(** The core read theorem reuses the existing progress result. Its input
    resources are instantiated from actual prior calls below; the new answer
    is existential and need not equal any previously retained reply. *)
Theorem complete s value:P.Good value(S.reference s)->G.Available bool unit who(S.reference s)->
 exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 S(S(length events))<=7 /\
 Runs(S(S(length events)))(state s StopBegin)(branch(E.with_stop s raw)answer) /\
 P.threads raw who=P.Returned(inl answer) /\
 (exists last,P.Good last raw) /\ Frames s(E.with_stop s raw).
Proof.
 intros Good Available.
 destruct(G.complete bool unit who(S.reference s)value Good Available)
  as[events[raw[answer[Call[Bound[Ready Last]]]]]].
 pose proof Call as[mid[Invoke[Ticks Reply]]].
 exists events,raw,answer;split;[exact Call|split;[exact Bound|split;[lia|split]]].
 - eapply more;[eapply invoke;exact Invoke|].
   replace(S(length events))with(length events+1)by lia.
   eapply append;[exact(ticks mid events raw Ticks(E.with_stop s mid)eq_refl)|].
   rewrite E.stop_twice;eapply more;[apply reply;exact Reply|constructor].
 - split;[exact Reply|split;[exact Last|apply stop_frames]].
Qed.
Theorem branch_control n low high s answer:
 NC.advance n(control low high StopBegin)(NC.ReadStop answer)=
 Some(control low high(phase(branch s answer))).
Proof. destruct answer;reflexivity. Qed.

(** Recover protocol validity and readiness from one real call, without
    adding a new availability invariant or equating its reply to the current
    value. The later count/mutex phases preserve this exact reference. *)
Theorem prior_call_resources before value events raw answer:
 P.Good value(S.reference before)->G.Call bool unit who(S.reference before)events raw answer->
 (exists last,P.Good last raw) /\ G.Available bool unit who raw.
Proof.
 intros Good Call.
 destruct(H.trace bool unit value(S.reference before)_ raw
  (G.actual bool unit who(S.reference before)events raw answer Call)Good)as[last[Observed After]].
 split;[exists last;exact After|right;exists(inl answer)].
 destruct Call as[mid[Invoke[Ticks Reply]]];exact Reply.
Qed.
Theorem resume_reference before events after:Z.Runs who before events after->
 S.reference(Z.runtime after)=S.reference(Z.runtime before).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];[reflexivity|].
 rewrite IH;exact(proj1(proj1(Z.frames who s event mid First))).
Qed.
Theorem after_zero_resume before value events raw answer queue visits out:
 P.Good value(S.reference before)->G.Call bool unit who(S.reference before)events raw answer->
 Z.Runs who(Z.state(D.runtime(D.next who(E.with_queue(E.with_stop before raw)queue)0))Z.Sleeping)
  visits(Z.state out Z.StopAgain)->
 exists fresh rawout replyValue,
 G.Call bool unit who(S.reference out)fresh rawout replyValue /\ length fresh<=5 /\
 S(S(length fresh))<=7 /\
 Runs(S(S(length fresh)))(state out StopBegin)(branch(E.with_stop out rawout)replyValue) /\
 P.threads rawout who=P.Returned(inl replyValue) /\
 (exists last,P.Good last rawout) /\ Frames out(E.with_stop out rawout).
Proof.
 intros Good Call Resume.
 destruct(prior_call_resources before value events raw answer Good Call)as[[last Valid]Available].
 pose proof(resume_reference _ _ _ Resume)as Same.
 change(S.reference out=raw)in Same.
 apply(complete out last);rewrite Same;assumption.
Qed.

Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
(** A branch has no physical effect. Every other overlay step executes
    exactly one existing caller primitive, including any holder tick. *)
Theorem caller before event after:Step before event after->
 W.common(runtime after)=W.common(runtime before) \/
 C.Step W.Value mode fuel pins ds hash parts base gate jobs
  (W.common(runtime before))(W.common(runtime after)).
Proof.
 intro Run;destruct Run as[s raw Invoke|s actor raw observed Tick|s answer Reply].
 - right;eapply E.stop_physical;eapply H.call;exact Invoke.
 - right;eapply E.stop_physical;eapply H.advance;exact Tick.
 - left;destruct answer;reflexivity.
Qed.
Theorem actual_call s events raw answer:G.Call bool unit who(S.reference s)events raw answer->
 exists visits,SourceParallelRuntimeMachine.Trace W.Value mode fuel pins ds hash parts base gate jobs
  (W.common s)visits(W.common(E.with_stop s raw)).
Proof.
 intro Call.
 exact(SourceParallelRuntimeReferences.stop_lift W.Value mode fuel pins ds hash parts base gate jobs
  _ _ _(G.actual bool unit who(S.reference s)events raw answer Call)(W.common s)eq_refl).
Qed.

Section Initialized.
Variables(sharedId:nat)(noMark:bool).
(** Construct the earlier ordered call and count path from one initialized
    worker history. Only the actual finite wait-resume trace is supplied:
    its notification/acquire prerequisites remain exactly those of Z. The
    NEW recursive stop read and branch are constructed as the conclusion.
    The old outer worker PC is explicitly retained at WaitBoundary. *)
Theorem initialized_after_wait stride programs actors s birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
  (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s who=Some(W.task birth(W.WaitBoundary timing low high))->
 exists requested,M.begin who(B.mutex s)=Some requested /\
 forall acquired,M.acquire who requested=Some acquired->exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 (answer=false->exists n queue countValue before,
  n<=9 /\
  F.Runs who ds hash base gate jobs sharedId noMark(5+length events+n)
   (F.embed(E.state s E.OldPrefix))(F.state before(F.Reading(L.DoneRead countValue))) /\
  W.scheduler before=queue /\
  W.workers before who=Some(W.task birth(W.WaitBoundary timing low high)) /\
  D.Resources who hash base gate ds jobs before countValue /\
  D.Step who(F.state before(F.Reading(L.DoneRead countValue)))(D.next who before countValue) /\
  (countValue=0->
   Z.Valid who hash base gate ds jobs(D.runtime(D.next who before 0))Z.Sleeping /\
   forall visits out,
   Z.Runs who(Z.state(D.runtime(D.next who before 0))Z.Sleeping)visits(Z.state out Z.StopAgain)->
   exists fresh rawout replyValue,
    G.Call bool unit who(S.reference out)fresh rawout replyValue /\ length fresh<=5 /\
    S(S(length fresh))<=7 /\
    Runs(S(S(length fresh)))(state out StopBegin)(branch(E.with_stop out rawout)replyValue) /\
    P.threads rawout who=P.Returned(inl replyValue) /\
    (exists last,P.Good last rawout) /\ Frames out(E.with_stop out rawout))).
Proof.
 intros History At.
 destruct(E.initialized_ordered who ds hash base gate jobs sharedId noMark mode fuel pins parts
  stride programs actors s birth timing low high History At)as[requested[Request Continue]].
 destruct(S.reference_good ds hash base gate jobs sharedId noMark stride programs actors s History)as[oldValue OldGood].
 exists requested;split;[exact Request|intros acquired Acquire].
 destruct(Continue acquired Acquire)as[events[raw[answer[Call[Bound[Entry[Locked Ready]]]]]]].
 exists events,raw,answer;split;[exact Call|split;[exact Bound|]].
 intro FalseReply;subst answer.
 set(locked:=E.with_mutex(E.with_mutex s requested)acquired).
 set(start:=E.runtime(E.branch who(E.with_stop locked raw)false)).
 assert(Stop:P.threads(S.reference start)who=P.Returned(inl false)).
 { destruct Call as[mid[Invoke[Ticks Reply]]];exact Reply. }
 destruct(D.complete_decision who ds hash base gate jobs sharedId noMark start(Ready eq_refl)Stop)
  as[n[queue[countValue[CountBound[Read[Resources[Current[Size[Good[Reply[Decision ValidAfter]]]]]]]]]]].
 set(before:=E.with_queue start queue).
 assert(Shape:before=E.with_queue(E.with_stop locked raw)queue).
 { unfold before,start;cbn[E.runtime E.branch];apply F.queue_twice. }
 exists n,queue,countValue,before;split;[exact CountBound|split].
 - eapply F.append;[exact(F.outer_history who ds hash base gate jobs sharedId noMark _ _ _ Entry)|exact Read].
 - split;[reflexivity|split;[exact At|split;[exact Resources|split;[exact Decision|]]]].
   intro Zero;split.
   + apply Z.zero_decision_resources;rewrite<-Zero;exact Resources.
   + intros visits out Resume;rewrite Shape in Resume.
     eapply(after_zero_resume locked oldValue events raw false queue visits out).
     * exact OldGood.
     * exact Call.
     * exact Resume.
Qed.
End Initialized.
End Semantics.
End Selected.
End SourceParallelWorkerRecurrentStopPhases.
Print Assumptions SourceParallelWorkerRecurrentStopPhases.complete.
Print Assumptions SourceParallelWorkerRecurrentStopPhases.after_zero_resume.
Print Assumptions SourceParallelWorkerRecurrentStopPhases.actual_call.
Print Assumptions SourceParallelWorkerRecurrentStopPhases.control_step.
Print Assumptions SourceParallelWorkerRecurrentStopPhases.initialized_after_wait.
