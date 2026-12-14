(** Source preparation only: not compiled or kernel accepted.
    An additive nextReady interval, following pinned ParInstall.lean 561-562:
    request/acquire the actual idle mutex, invoke and physically complete the
    second stop Get, then select the held deferred-count read only on false.
    Old worker prefixes embed unchanged. The old WaitBoundary remains an
    origin marker; the new PCs are explicitly separate from old WorkerPC.
    Mutex acquisition remains an actual enabled primitive, not an unowned
    premise or a liveness assertion. Stop ticks are actual reference ticks;
    mapping foreign ticks to their outer worker PCs remains separate.
    No condition wait, wake, unlock, recursion or fairness is claimed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelInstallBody SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopAvailability SourceParallelWorkerQueueMutexAvailability
 SourceParallelCallerMachine SourcePromiseCallerAmbient
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorActiveProtocol SourceSchedulerRawDeferredState
 SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts SourceSchedulerMutex
 SourceDeferredCallerProgram SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefGetCall SourceTypedRefTickRuns.
Unset Implicit Arguments.
Module SourceParallelWorkerWaitEntryPhases.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module Q:=SourceSchedulerQueueActorState.
Module E:=SourceSchedulerQueueActorAmbientExecution.
Module I:=SourceSchedulerQueueActorIdleMutex.
Module A:=SourceSchedulerIdleMutexActions.
Module F:=SourceSchedulerIdleMutexFacts.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerRawDeferredState.
Module D:=SourceDeferredCallerProgram.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module G:=SourceTypedRefGetCall.
Module T:=SourceTypedRefTickRuns.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Definition Packet:=SourceParallelInstallBody.Packet.

(** Both setters retain every existing outer field. In particular, they
    neither replace the scheduler by a separately initialized instance nor
    invent an old worker PC for the new continuation. *)
Definition with_common s common:=W.state common(W.workers s)(W.origins s)(W.drainRef s)(W.mainPC s).
Definition with_queue s queue:=with_common s(W.queued s queue).
Definition with_stop s raw:=with_common s(W.stopped(W.common s)raw).
Definition with_mutex s mutex:=with_queue s(I.apply_mutex Packet(W.scheduler s)mutex).
Lemma queue_selected s queue:W.scheduler(with_queue s queue)=queue.
Proof. reflexivity. Qed.
Lemma stop_selected s raw:S.reference(with_stop s raw)=raw.
Proof. reflexivity. Qed.
Lemma stop_queue s raw:W.scheduler(with_stop s raw)=W.scheduler s.
Proof. reflexivity. Qed.
Lemma queue_stop s queue:S.reference(with_queue s queue)=S.reference s.
Proof. reflexivity. Qed.
Lemma mutex_count s mutex:B.count_reference(with_mutex s mutex)=B.count_reference s.
Proof. reflexivity. Qed.
Lemma stop_count s raw:B.count_reference(with_stop s raw)=B.count_reference s.
Proof. reflexivity. Qed.
Lemma stop_same s:with_stop s(S.reference s)=s.
Proof. destruct s as[common workers origins drain main];destruct common;reflexivity. Qed.
Lemma stop_twice s first second:with_stop(with_stop s first)second=with_stop s second.
Proof. reflexivity. Qed.

Inductive Phase:=OldPrefix|LockBegin|LockPending|StopBegin|StopPending|CountBegin|UnlockBegin.
Record State:=state{runtime:W.State;phase:Phase}.
Section Selected.
Variable who:nat.
Definition branch s(answer:bool):=if answer then state s UnlockBegin else
 state(with_queue s(SourceSchedulerQueueActorIdleRead.enter Packet who(W.scheduler s)))CountBegin.
Lemma branch_count s answer:B.count_reference(runtime(branch s answer))=B.count_reference s.
Proof. destruct answer;reflexivity. Qed.
Lemma continuation_origin s requested acquired raw answer observer:
 W.workers(runtime(branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer))observer=W.workers s observer /\
 W.origins(runtime(branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer))=W.origins s /\
 W.drainRef(runtime(branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer))=W.drainRef s /\
 W.mainPC(runtime(branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer))=W.mainPC s.
Proof. destruct answer;repeat split;reflexivity. Qed.
Definition Returned s:=exists answer,Q.actors Packet(W.scheduler s)who=Q.Ready(D.Return answer).
Definition Locked hash base gate ds jobs s:=
 E.Valid Packet hash base gate ds jobs(W.scheduler s) /\ Returned s /\
 L.Held Packet who(W.scheduler s) /\ R.transaction Packet(Q.shared Packet(W.scheduler s))=None.
Lemma locked_stop hash base gate ds jobs s raw:
 Locked hash base gate ds jobs s->Locked hash base gate ds jobs(with_stop s raw).
Proof. exact(fun Before=>Before). Qed.
Theorem count_entry hash base gate ds jobs s:
 Locked hash base gate ds jobs s->
 L.Invariant Packet who hash base gate ds jobs
 (L.mkState Packet(W.scheduler(runtime(branch s false)))L.ReadyRead).
Proof.
 intros[[Good[Quiet[Protocol Rest]]][[answer At][Held Transaction]]].
 change(L.Invariant Packet who hash base gate ds jobs(L.enter Packet who(W.scheduler s))).
 eapply L.entered;[exact Good|exact Quiet|exact Protocol|exact At|exact Held|exact Transaction].
Qed.
Theorem acquired_locked hash base gate ds jobs s answer acquired:
 E.Valid Packet hash base gate ds jobs(W.scheduler s)->
 Q.actors Packet(W.scheduler s)who=Q.Ready(D.Return answer)->
 M.acquire who(B.mutex s)=Some acquired->
 Locked hash base gate ds jobs(with_mutex s acquired).
Proof.
 intros Before At Acquire.
 assert(Actual:E.Step Packet hash base gate ds jobs(W.scheduler s)
  (I.apply_mutex Packet(W.scheduler s)acquired)).
 { eapply E.idle with(operation:=A.Acquire)(who:=who)(answer:=answer);
   [exact At|exact I|exact Acquire]. }
 split;[eapply E.one;[exact Actual|exact Before]|split].
 - exists answer;exact At.
 - split.
   + change(M.threads acquired who=M.Held);exact(proj2(proj2(F.acquired who(B.mutex s)acquired Acquire))).
   + exact(proj2(F.before_acquire Packet hash base gate ds jobs(Q.shared Packet(W.scheduler s))who acquired
      (Q.shared_valid Packet hash base gate ds jobs(W.scheduler s)(proj1 Before))Acquire)).
Qed.

Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Inductive Step:State->State->Prop:=
 |old:forall s actor out,W.Step ds hash base gate jobs sharedId noMark s actor out->
   Step(state s OldPrefix)(state out OldPrefix)
 |enter:forall s birth timing low high,
   W.workers s who=Some(W.task birth(W.WaitBoundary timing low high))->
   Step(state s OldPrefix)(state s LockBegin)
 |request:forall s requested,M.begin who(B.mutex s)=Some requested->
   Step(state s LockBegin)(state(with_mutex s requested)LockPending)
 |acquire:forall s acquired,M.acquire who(B.mutex s)=Some acquired->
   Step(state s LockPending)(state(with_mutex s acquired)StopBegin)
 |invoke:forall s raw,H.invoke bool unit who H.Get(S.reference s)=Some raw->
   Step(state s StopBegin)(state(with_stop s raw)StopPending)
 |tick:forall s caller raw event,P.tick caller(S.reference s)=Some(raw,event)->
   Step(state s StopPending)(state(with_stop s raw)StopPending)
 |reply:forall s answer,P.threads(S.reference s)who=P.Returned(inl answer)->
   Step(state s StopPending)(branch s answer).
Inductive Runs:nat->State->State->Prop:=
 |done:forall s,Runs 0 s s
 |more:forall n before middle after,Step before middle->Runs n middle after->Runs(S n)before after.
Theorem append n before middle m after:Runs n before middle->Runs m middle after->Runs(n+m)before after.
Proof.
 intro Run;induction Run as[s|n s middle out First Rest IH];intro Tail;
 [exact Tail|cbn;eapply more;[exact First|apply IH;exact Tail]].
Qed.
Theorem old_prefix s actors out:W.Runs ds hash base gate jobs sharedId noMark s actors out->
 Runs(length actors)(state s OldPrefix)(state out OldPrefix).
Proof.
 intro Run;induction Run as[s|s actor mid actors out First Rest IH];[constructor|].
 cbn;eapply more;[exact(old s actor mid First)|exact IH].
Qed.
Theorem stop_ticks raw events out:T.Runs bool unit raw events out->forall s,S.reference s=raw->
 Runs(length events)(state s StopPending)(state(with_stop s out)StopPending).
Proof.
 intro Run;induction Run as[raw|raw caller event middle events out First Rest IH];intros s Reference.
 - rewrite<-Reference,stop_same;constructor.
 - cbn;eapply more.
   + eapply tick;rewrite Reference;exact First.
   + rewrite<-(stop_twice s middle out);apply IH;reflexivity.
Qed.

(** The endpoint is constructed from invocation and primitive ticks. It is
    not a premise. Both possible retained boolean replies are represented;
    only false activates the count reader. *)
Theorem stop_complete hash0 base0 gate0 ds0 jobs0 s value:
 Locked hash0 base0 gate0 ds0 jobs0 s->P.Good value(S.reference s)->
 G.Available bool unit who(S.reference s)->exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 Runs(S(S(length events)))(state s StopBegin)(branch(with_stop s raw)answer) /\
 Locked hash0 base0 gate0 ds0 jobs0(with_stop s raw) /\
 (answer=false->L.Invariant Packet who hash0 base0 gate0 ds0 jobs0
  (L.mkState Packet(W.scheduler(runtime(branch(with_stop s raw)answer)))L.ReadyRead)).
Proof.
 intros Lock Good Available.
 destruct(G.complete bool unit who(S.reference s)value Good Available)
  as[events[raw[answer[Call[Bound[AvailableAfter GoodAfter]]]]]].
 destruct Call as[middle[Invoke[Ticks Reply]]].
 exists events,raw,answer;split;[exists middle;split;[exact Invoke|split;assumption]|split;[exact Bound|split]].
 - eapply more;[eapply invoke;exact Invoke|].
   replace(S(length events))with(length events+1)by lia.
   eapply append.
   + exact(stop_ticks middle events raw Ticks(with_stop s middle)eq_refl).
   + rewrite stop_twice;eapply more;[apply reply;exact Reply|constructor].
 - split;[apply locked_stop;exact Lock|].
   intro Equal;subst answer;apply count_entry;apply locked_stop;exact Lock.
Qed.

Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
(** The new mutex steps are actual existing ambient/caller instructions.
    The count-entry selection is a new local administrative instruction;
    it is not incorrectly asserted to satisfy the old Free-only entry. *)
Theorem idle_physical s operation mutex answer:
 Q.actors Packet(W.scheduler s)who=Q.Ready(D.Return answer)->
 A.Allowed operation(R.raw Packet(Q.shared Packet(W.scheduler s)))->
 A.run operation who(B.mutex s)=Some mutex->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs
 (W.common s)(W.common(with_mutex s mutex)).
Proof.
 intros At Allowed Run;apply C.scheduler.
 eapply SourcePromiseCallerAmbient.one.
 - eapply E.idle with(who:=who)(answer:=answer)(operation:=operation);
   [exact At|exact Allowed|exact Run].
 - reflexivity.
 - reflexivity.
Qed.
Theorem stop_physical s raw event:H.Step bool unit(S.reference s)event raw->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(W.common s)(W.common(with_stop s raw)).
Proof. intro Actual;eapply C.stopping;exact Actual. Qed.

(** All resources come from one initialized accepted old prefix. Request
    readiness is unconditional at this boundary; acquisition is conditional
    on its real primitive result. No owner-none/transaction-none/read-endpoint
    assumption is supplied by the caller. No acquisition fairness is inferred. *)
Theorem initialized_ordered stride programs actors s birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s who=Some(W.task birth(W.WaitBoundary timing low high))->
 exists requested,M.begin who(B.mutex s)=Some requested /\
 forall acquired,M.acquire who requested=Some acquired->exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 Runs(5+length events)(state s OldPrefix)
  (branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer) /\
 Locked hash base gate ds jobs(with_stop(with_mutex(with_mutex s requested)acquired)raw) /\
 (answer=false->L.Invariant Packet who hash base gate ds jobs
  (L.mkState Packet(W.scheduler(runtime
   (branch(with_stop(with_mutex(with_mutex s requested)acquired)raw)answer)))L.ReadyRead)).
Proof.
 intros History At.
 destruct(B.wait_request ds hash base gate jobs sharedId noMark stride programs actors s who birth timing low high History At)
  as[requested[Request Rest]].
 exists requested;split;[exact Request|intros acquired Acquire].
 pose proof(W.initialized_scheduler mode fuel pins ds hash parts base gate jobs sharedId noMark stride programs actors s History)as InitialValid.
 destruct(B.selected_returned ds hash base gate jobs sharedId noMark stride programs actors s who birth(W.WaitBoundary timing low high)History At eq_refl)
  as[previous ReturnedControl].
 assert(RequestValid:E.Valid Packet hash base gate ds jobs(W.scheduler(with_mutex s requested))).
 { eapply E.one;[eapply E.idle with(operation:=A.Request)(who:=who)(answer:=previous);
   [exact ReturnedControl|exact I|exact Request]|exact InitialValid]. }
 assert(Lock:Locked hash base gate ds jobs(with_mutex(with_mutex s requested)acquired)).
 { eapply acquired_locked with(answer:=previous);[exact RequestValid|exact ReturnedControl|exact Acquire]. }
 pose proof(S.wait_entry ds hash base gate jobs sharedId noMark stride programs actors s who birth timing low high History At)as Available.
 destruct(S.reference_good ds hash base gate jobs sharedId noMark stride programs actors s History)as[value Good].
 destruct(stop_complete hash base gate ds jobs(with_mutex(with_mutex s requested)acquired)value Lock Good Available)
  as[events[raw[answer[Call[Bound[StopRun[FinalLock Count]]]]]]].
 exists events,raw,answer;split;[exact Call|split;[exact Bound|split]].
 - cbn[Nat.add];eapply more;[eapply enter;exact At|].
   eapply more;[exact(request s requested Request)|].
   eapply more;[exact(acquire(with_mutex s requested)acquired Acquire)|exact StopRun].
 - split;assumption.
Qed.
End Semantics.
End Program.
End Selected.
End SourceParallelWorkerWaitEntryPhases.
Print Assumptions SourceParallelWorkerWaitEntryPhases.old_prefix.
Print Assumptions SourceParallelWorkerWaitEntryPhases.idle_physical.
Print Assumptions SourceParallelWorkerWaitEntryPhases.stop_complete.
Print Assumptions SourceParallelWorkerWaitEntryPhases.initialized_ordered.
