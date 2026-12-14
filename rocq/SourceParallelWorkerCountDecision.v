(** Source preparation only: not compiled or kernel accepted.
    The source tests the retained count, not a new read of current state.
    Its fresh held-read history additionally derives equality to current
    staged count. A zero reply enables the real atomic wait/release-to-sleep;
    a nonzero reply skips waiting and enables the real unlock. No wake,
    wait return, recursive nextReady completion or fairness is claimed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine
 SourceParallelWorkerStopAvailability SourceParallelWorkerQueueMutexAvailability
 SourceParallelWorkerWaitEntryPhases SourceParallelWorkerHeldCountContinuation
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorHeldReadValue
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions SourceSchedulerMutex
 SourceSchedulerRawDeferredState SourceSchedulerDeferredLock SourceDeferredConcurrentRefs
 SourceDeferredCriticalStages SourceTreeCore SourceTypedRefProtocol SourceTypedRefGetCall
 SourcePromiseCallerAmbient SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourceParallelWorkerCountDecision.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module F:=SourceParallelWorkerHeldCountContinuation.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module V:=SourceSchedulerQueueActorHeldReadValue.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module A:=SourceSchedulerQueueActorActiveProtocol.
Module I:=SourceSchedulerQueueActorIdleMutex.
Module O:=SourceSchedulerIdleMutexActions.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerRawDeferredState.
Module K:=SourceSchedulerDeferredLock.
Module N:=SourceDeferredConcurrentRefs.
Module D:=SourceDeferredCriticalStages.
Module P:=SourceTypedRefProtocol.
Module G:=SourceTypedRefGetCall.
Definition Packet:=SourceParallelInstallBody.Packet.
Definition operation value:=if value=?0 then O.Wait else O.Release.
Definition thread_after value:=if value=?0 then M.Sleeping else M.Released.
Inductive Phase:=SleepEntered|Unlocked.
Definition phase_after value:=if value=?0 then SleepEntered else Unlocked.
Record Result:=result{runtime:W.State;phase:Phase}.
Definition Valid hash base gate ds jobs s:=Q.Valid Packet hash base gate ds jobs s /\ Q.Quiet Packet s /\ A.Valid Packet s.
Lemma zero_operation value:operation value=O.Wait<->value=0.
Proof. unfold operation;destruct(value=?0)eqn:Zero;[apply Nat.eqb_eq in Zero;split;auto|split;[discriminate|intro Equal;subst value;discriminate]]. Qed.
Lemma nonzero_operation value:operation value=O.Release<->value<>0.
Proof.
 unfold operation;destruct(value=?0)eqn:Zero.
 - apply Nat.eqb_eq in Zero;subst value;split;[discriminate|intro Different;contradiction].
 - apply Nat.eqb_neq in Zero;split;[intro;exact Zero|intro;reflexivity].
Qed.
Section Selected.
Variable who:nat.
Definition released s value:=M.leave(B.mutex s)who(thread_after value).
Definition next s value:=result(E.with_mutex s(released s value))(phase_after value).
(** No current-count or output-state premise guards this source step.
    Phase and retained replies select it; the actual primitive supplies it. *)
Inductive Step:F.State->Result->Prop:=
 |decide:forall s value mutex,
   P.threads(S.reference s)who=P.Returned(inl false)->
   P.threads(L.ref Packet(W.scheduler s))who=P.Returned(inl value)->
   O.run(operation value)who(B.mutex s)=Some mutex->
   Step(F.state s(F.Reading(L.DoneRead value)))(result(E.with_mutex s mutex)(phase_after value)).
Definition Resources hash base gate ds jobs s value:=
 L.Invariant Packet who hash base gate ds jobs(L.mkState Packet(W.scheduler s)(L.DoneRead value)).
Theorem allowed hash base gate ds jobs s value:Resources hash base gate ds jobs s value->
 O.Allowed(operation value)(X.raw Packet(W.scheduler s)).
Proof.
 intro Before;unfold operation;destruct(value=?0);exact(L.inactive Packet who hash base gate ds jobs _ Before).
Qed.
Theorem action hash base gate ds jobs s value:Resources hash base gate ds jobs s value->
 O.run(operation value)who(B.mutex s)=Some(released s value).
Proof.
 intro Before.
 pose proof(L.owner Packet who hash base gate ds jobs _ Before)as Owner.
 pose proof(proj1(proj2(proj2 Before)))as Held.
 change(M.owner(B.mutex s)=Some who)in Owner.
 change(M.threads(B.mutex s)who=M.Held)in Held.
 unfold operation,released,thread_after;destruct(value=?0);cbn[O.run];
 unfold M.wait,M.unlock;rewrite Owner,Held,Nat.eqb_refl;reflexivity.
Qed.
Theorem enabled hash base gate ds jobs s value:Resources hash base gate ds jobs s value->
 P.threads(S.reference s)who=P.Returned(inl false)->
 P.threads(L.ref Packet(W.scheduler s))who=P.Returned(inl value)->
 Step(F.state s(F.Reading(L.DoneRead value)))(next s value).
Proof. intros Before Stop Count;apply decide;[exact Stop|exact Count|exact(action hash base gate ds jobs s value Before)]. Qed.
Theorem after_valid hash base gate ds jobs s value:Resources hash base gate ds jobs s value->
 Valid hash base gate ds jobs(W.scheduler(runtime(next s value))).
Proof.
 intro Before;pose proof Before as[Good[Quiet[Held[Transaction[At Other]]]]].
 pose proof(action hash base gate ds jobs s value Before)as Run.
 pose proof(allowed hash base gate ds jobs s value Before)as Allowed.
 destruct(I.preserved Packet(operation value)who(W.scheduler s)(released s value)(Some value)
  hash base gate ds jobs Good Quiet At Allowed Run)as[After Ready].
 split;[exact After|split;[exact Ready|]].
 eapply A.idle;[exact At|exact Run|exact(L.returned_protocol Packet who hash base gate ds jobs _ value Before)].
Qed.
Theorem after_fields s value:
 F.Frames s(runtime(next s value)) /\
 B.count_reference(runtime(next s value))=B.count_reference s /\
 V.value Packet(W.scheduler(runtime(next s value)))=V.value Packet(W.scheduler s) /\
 M.owner(B.mutex(runtime(next s value)))=None /\
 M.threads(B.mutex(runtime(next s value)))who=thread_after value.
Proof.
 split;[apply F.queue_frames|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
 change(M.replace(M.threads(B.mutex s))who(thread_after value)who=thread_after value);apply M.same.
Qed.
Theorem ambient hash base gate ds jobs s value:Resources hash base gate ds jobs s value->
 SourceSchedulerQueueActorAmbientExecution.Step Packet hash base gate ds jobs
  (W.scheduler s)(W.scheduler(runtime(next s value))).
Proof.
 intro Before;pose proof(proj1(proj2(proj2(proj2(proj2 Before)))))as At.
 eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=operation value)(who:=who)(answer:=Some value).
 - exact At.
 - exact(allowed hash base gate ds jobs s value Before).
 - exact(action hash base gate ds jobs s value Before).
Qed.

Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
(** Construct the fresh count path and its current-value relation before
    deriving the final primitive. No count equality or endpoint is assumed. *)
Theorem complete_decision s:
 L.Invariant Packet who hash base gate ds jobs(L.mkState Packet(W.scheduler s)L.ReadyRead)->
 P.threads(S.reference s)who=P.Returned(inl false)->exists n queue value,
 n<=9 /\
 F.Runs who ds hash base gate jobs sharedId noMark n(F.state s(F.Reading L.ReadyRead))
  (F.state(E.with_queue s queue)(F.Reading(L.DoneRead value))) /\
 Resources hash base gate ds jobs(E.with_queue s queue)value /\
 value=V.value Packet queue /\
 value=SourceTreeCore.size(D.tree(K.queue(N.control(X.raw Packet queue)))) /\
 P.Good value(L.ref Packet queue) /\
 P.threads(L.ref Packet queue)who=P.Returned(inl value) /\
 Step(F.state(E.with_queue s queue)(F.Reading(L.DoneRead value)))(next(E.with_queue s queue)value) /\
 Valid hash base gate ds jobs(W.scheduler(runtime(next(E.with_queue s queue)value))).
Proof.
 intros Before Stop.
 destruct(L.complete Packet who hash base gate ds jobs(W.scheduler s)Before)
  as[n[queue[value[Bound[Read[After[Reply Rest]]]]]]].
 destruct(V.returned_current Packet who hash base gate ds jobs n(W.scheduler s)queue value Before Read)
  as[Current[Unchanged Good]].
 exists n,queue,value;split;[exact Bound|split].
 - exact(F.read_history who ds hash base gate jobs sharedId noMark n _ _ Read s eq_refl).
 - split;[exact After|split;[exact Current|split]].
   + rewrite Current;exact(V.idle_size Packet who hash base gate ds jobs _ After).
   + split;[exact Good|split;[exact Reply|split]].
     * eapply enabled;[exact After|exact Stop|exact Reply].
     * apply after_valid;exact After.
Qed.
Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem caller s value:Resources hash base gate ds jobs s value->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(W.common s)(W.common(runtime(next s value))).
Proof.
 intro Before;apply C.scheduler;eapply SourcePromiseCallerAmbient.one.
 - exact(ambient hash base gate ds jobs s value Before).
 - reflexivity.
 - reflexivity.
Qed.
(** One initialized history supplies the ordered stop and count calls.
    A true stop reply is retained as the earlier unlock boundary. For a
    false reply, this theorem constructs the count comparison and ONE
    enabled primitive. A sleeping caller has not yet returned from wait. *)
Theorem initialized_decision stride programs actors s birth timing low high:
 W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs)actors s->
 W.workers s who=Some(W.task birth(W.WaitBoundary timing low high))->
 exists requested,M.begin who(B.mutex s)=Some requested /\
 forall acquired,M.acquire who requested=Some acquired->exists events raw answer,
 G.Call bool unit who(S.reference s)events raw answer /\ length events<=5 /\
 (answer=false->exists n queue value before,
  5+length events+n+1<=20 /\
  F.Runs who ds hash base gate jobs sharedId noMark(5+length events+n)
   (F.embed(E.state s E.OldPrefix))(F.state before(F.Reading(L.DoneRead value))) /\
  W.scheduler before=queue /\ value=V.value Packet queue /\
  value=SourceTreeCore.size(D.tree(K.queue(N.control(X.raw Packet queue)))) /\
  P.Good value(L.ref Packet queue) /\
  P.threads(S.reference before)who=P.Returned(inl false) /\
  P.threads(L.ref Packet queue)who=P.Returned(inl value) /\
  W.workers before who=Some(W.task birth(W.WaitBoundary timing low high)) /\
  Step(F.state before(F.Reading(L.DoneRead value)))(next before value) /\
  Valid hash base gate ds jobs(W.scheduler(runtime(next before value)))).
Proof.
 intros History At.
 destruct(E.initialized_ordered who ds hash base gate jobs sharedId noMark mode fuel pins parts
  stride programs actors s birth timing low high History At)as[requested[Request Continue]].
 exists requested;split;[exact Request|intros acquired Acquire].
 destruct(Continue acquired Acquire)as[events[raw[answer[Call[Bound[Entry[Locked Ready]]]]]]].
 exists events,raw,answer;split;[exact Call|split;[exact Bound|]].
 intro FalseReply;subst answer.
 set(start:=E.runtime(E.branch who(E.with_stop(E.with_mutex(E.with_mutex s requested)acquired)raw)false)).
 assert(Stop:P.threads(S.reference start)who=P.Returned(inl false)).
 { destruct Call as[middle[Invoke[Ticks Reply]]];exact Reply. }
 destruct(complete_decision start(Ready eq_refl)Stop)
  as[n[queue[value[CountBound[Read[After[Current[Size[Good[Reply[Decision ValidAfter]]]]]]]]]]].
 exists n,queue,value,(E.with_queue start queue);split;[lia|split].
 - eapply F.append;[exact(F.outer_history who ds hash base gate jobs sharedId noMark _ _ _ Entry)|exact Read].
 - split;[reflexivity|split;[exact Current|split;[exact Size|split;[exact Good|split;[exact Stop|split;[exact Reply|split;[exact At|split;assumption]]]]]]].
Qed.
End Semantics.
End Program.
End Selected.
End SourceParallelWorkerCountDecision.
Print Assumptions SourceParallelWorkerCountDecision.action.
Print Assumptions SourceParallelWorkerCountDecision.complete_decision.
Print Assumptions SourceParallelWorkerCountDecision.initialized_decision.
