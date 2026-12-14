(** Source preparation only: not compiled or kernel accepted.
    Continue the selected worker AFTER CountDecision's atomic wait entry.
    A real notification changes Sleeping to Reacquiring; a successful
    actual acquire is the modeled wait return; only then can the source
    post-wait unlock lead to the next stop-test boundary (ParInstall 563-565).
    Notification occurrence and acquisition success are explicit. No wake,
    fairness, native condition-variable implementation, foreign outer-PC
    placement or recursive nextReady completion is inferred. The new PCs
    remain separate from the old W.WorkerPC, whose WaitBoundary is retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelInstallBody
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine
 SourceParallelWorkerStopAvailability SourceParallelWorkerQueueMutexAvailability
 SourceParallelWorkerWaitEntryPhases SourceParallelWorkerHeldCountContinuation
 SourceParallelWorkerCountDecision SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorActiveProtocol
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerRawDeferredState
 SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceDeferredCallerProgram
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace
 SourcePromiseCallerAmbient SourceSchedulerQueueActorPacketOrigin SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerWaitResumePhases.
Module W:=SourceParallelWorkerClaimMachine.
Module C:=SourceParallelCallerMachine.
Module S:=SourceParallelWorkerStopAvailability.
Module B:=SourceParallelWorkerQueueMutexAvailability.
Module E:=SourceParallelWorkerWaitEntryPhases.
Module F:=SourceParallelWorkerHeldCountContinuation.
Module D:=SourceParallelWorkerCountDecision.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module A:=SourceSchedulerQueueActorActiveProtocol.
Module I:=SourceSchedulerQueueActorIdleMutex.
Module O:=SourceSchedulerIdleMutexActions.
Module MF:=SourceSchedulerIdleMutexFacts.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerRawDeferredState.
Module K:=SourceSchedulerDeferredLock.
Module N:=SourceDeferredConcurrentRefs.
Module P:=SourceTypedRefProtocol.
Module NC:=SourceSchedulerNextReadyControl.
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive Phase:=Sleeping|Reacquiring|WaitReturned|StopAgain.
Record State:=state{runtime:W.State;phase:Phase}.
Definition control low high pc:=NC.mkState low high(match pc with
 |Sleeping=>NC.Sleeping|Reacquiring=>NC.Reacquiring
 |WaitReturned=>NC.Unlock|StopAgain=>NC.Stop end).
Section Selected.
Variable who:nat.
Definition Returned s:=exists answer,
 Q.actors Packet(W.scheduler s)who=Q.Ready(SourceDeferredCallerProgram.Return answer).
Definition Facts s pc:=match pc with
 |Sleeping=>M.threads(B.mutex s)who=M.Sleeping
 |Reacquiring=>M.threads(B.mutex s)who=M.Reacquiring
 |WaitReturned=>M.threads(B.mutex s)who=M.Held /\
   K.active(N.control(X.raw Packet(W.scheduler s)))=None /\
   R.transaction Packet(Q.shared Packet(W.scheduler s))=None
 |StopAgain=>M.threads(B.mutex s)who=M.Released end.
Definition Valid hash base gate ds jobs s pc:=
 D.Valid hash base gate ds jobs(W.scheduler s) /\ Returned s /\ Facts s pc.

(** Each event carries one existing concrete primitive. An ambient notice
    does not identify a native notifying instruction or its outer worker PC. *)
Inductive Step:State->NC.Event->State->Prop:=
 |wake_one:forall s notifier answer mutex,
   Q.actors Packet(W.scheduler s)notifier=Q.Ready(SourceDeferredCallerProgram.Return answer)->
   M.wake who(B.mutex s)=Some mutex->
   Step(state s Sleeping)NC.Woken(state(E.with_mutex s mutex)Reacquiring)
 |wake_all:forall s notifier answer,
   Q.actors Packet(W.scheduler s)notifier=Q.Ready(SourceDeferredCallerProgram.Return answer)->
   M.threads(B.mutex s)who=M.Sleeping->
   Step(state s Sleeping)NC.Woken(state(E.with_mutex s(M.notify_all(B.mutex s)))Reacquiring)
 |reacquire:forall s mutex,M.acquire who(B.mutex s)=Some mutex->
   Step(state s Reacquiring)NC.Acquired(state(E.with_mutex s mutex)WaitReturned)
 |unlock:forall s mutex,M.unlock who(B.mutex s)=Some mutex->
   Step(state s WaitReturned)NC.Unlocked(state(E.with_mutex s mutex)StopAgain).
Inductive Runs:State->list NC.Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.

Lemma idle_valid hash base gate ds jobs s actor answer operation mutex:
 D.Valid hash base gate ds jobs(W.scheduler s)->
 Q.actors Packet(W.scheduler s)actor=Q.Ready(SourceDeferredCallerProgram.Return answer)->
 O.Allowed operation(X.raw Packet(W.scheduler s))->
 O.run operation actor(B.mutex s)=Some mutex->
 D.Valid hash base gate ds jobs(W.scheduler(E.with_mutex s mutex)).
Proof.
 intros[Good[Quiet Protocol]]At Allowed Run.
 destruct(I.preserved Packet operation actor(W.scheduler s)mutex answer
  hash base gate ds jobs Good Quiet At Allowed Run)as[After Ready].
 split;[exact After|split;[exact Ready|]].
 eapply A.idle;[exact At|exact Run|exact Protocol].
Qed.
Lemma returned_mutex s mutex:Returned s->Returned(E.with_mutex s mutex).
Proof. exact(fun Before=>Before). Qed.
Lemma wake_phase s mutex:M.wake who(B.mutex s)=Some mutex->M.threads mutex who=M.Reacquiring.
Proof.
 unfold M.wake;destruct(M.threads(B.mutex s)who);try discriminate.
 intro Run;injection Run as Equal;subst mutex;cbn[M.local M.threads];apply M.same.
Qed.
Theorem preserved hash base gate ds jobs before event after:
 Step before event after->Valid hash base gate ds jobs(runtime before)(phase before)->
 Valid hash base gate ds jobs(runtime after)(phase after).
Proof.
 intro Run;destruct Run as[s notifier answer mutex At Wake|s notifier answer At Sleep|s mutex Acquire|s mutex Unlock];
 intros[Good[ReturnedBefore PhaseBefore]].
 - split;[eapply idle_valid with(actor:=notifier)(answer:=answer)(operation:=O.Wake who);
   [exact Good|exact At|exact I|exact Wake]|split].
   + apply returned_mutex;exact ReturnedBefore.
   + exact(wake_phase s mutex Wake).
 - split;[eapply idle_valid with(actor:=notifier)(answer:=answer)(operation:=O.NotifyAll);
   [exact Good|exact At|exact I|reflexivity]|split].
   + apply returned_mutex;exact ReturnedBefore.
   + change(match M.threads(B.mutex s)who with M.Sleeping=>M.Reacquiring|p=>p end=M.Reacquiring).
     rewrite Sleep;reflexivity.
 - destruct ReturnedBefore as[answer At].
   destruct(MF.before_acquire Packet hash base gate ds jobs(Q.shared Packet(W.scheduler s))who mutex
    (Q.shared_valid Packet hash base gate ds jobs(W.scheduler s)(proj1 Good))Acquire)as[Inactive Transaction].
   split;[eapply idle_valid with(actor:=who)(answer:=answer)(operation:=O.Acquire);
    [exact Good|exact At|exact I|exact Acquire]|split;[exists answer;exact At|]].
   split;[exact(proj2(proj2(MF.acquired who(B.mutex s)mutex Acquire)))|split;assumption].
 - destruct ReturnedBefore as[answer At].
   destruct PhaseBefore as[Held[Inactive Transaction]].
   split;[eapply idle_valid with(actor:=who)(answer:=answer)(operation:=O.Release);
    [exact Good|exact At|exact Inactive|exact Unlock]|split;[exists answer;exact At|]].
   exact(proj2(MF.unlocked who(B.mutex s)mutex Unlock)).
Qed.
Theorem history hash base gate ds jobs before events after:
 Runs before events after->Valid hash base gate ds jobs(runtime before)(phase before)->
 Valid hash base gate ds jobs(runtime after)(phase after).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intro Before;
 [exact Before|apply IH;eapply preserved;[exact First|exact Before]].
Qed.
Theorem control_step n low high before event after:Step before event after->
 NC.advance n(control low high(phase before))event=Some(control low high(phase after)).
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem control_history n low high before events after:Runs before events after->
 SourceSchedulerNextReadyTrace.Runs n(control low high(phase before))events(control low high(phase after)).
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];
 [constructor|eapply SourceSchedulerNextReadyTrace.more;[eapply control_step;exact First|exact IH]].
Qed.
Theorem frames before event after:Step before event after->
 F.Frames(runtime before)(runtime after) /\
 B.count_reference(runtime after)=B.count_reference(runtime before) /\
 Q.actors Packet(W.scheduler(runtime after))=Q.actors Packet(W.scheduler(runtime before)).
Proof. intro Run;destruct Run;repeat split;reflexivity. Qed.

Theorem unlock_enabled hash base gate ds jobs s:
 Valid hash base gate ds jobs s WaitReturned->
 M.unlock who(B.mutex s)=Some(M.leave(B.mutex s)who M.Released).
Proof.
 intros[Good[ReturnedBefore[Held[Inactive Transaction]]]].
 pose proof(Q.shared_valid Packet hash base gate ds jobs(W.scheduler s)(proj1 Good))as Shared.
 pose proof(proj1(proj1(proj1(proj2 Shared))))as MutexValid.
 assert(Owner:M.owner(B.mutex s)=Some who)by(apply(proj2(MutexValid who));exact Held).
 unfold M.unlock;rewrite Owner,Held,Nat.eqb_refl;reflexivity.
Qed.
(** A primitive acquisition result, not an assumed free owner or completed
    wait endpoint, is the input. Its successful result derives transaction
    absence and enables the following concrete unlock. *)
Theorem resume hash base gate ds jobs s acquired:
 Valid hash base gate ds jobs s Reacquiring->M.acquire who(B.mutex s)=Some acquired->
 exists out,Runs(state s Reacquiring)[NC.Acquired;NC.Unlocked](state out StopAgain) /\
 Valid hash base gate ds jobs out StopAgain /\ F.Frames s out /\
 B.count_reference out=B.count_reference s /\ M.owner(B.mutex out)=None /\
 M.threads(B.mutex out)who=M.Released.
Proof.
 intros Before Acquire.
 set(locked:=E.with_mutex s acquired).
 assert(First:Step(state s Reacquiring)NC.Acquired(state locked WaitReturned))by(apply reacquire;exact Acquire).
 pose proof(preserved hash base gate ds jobs _ _ _ First Before)as Locked.
 pose proof(unlock_enabled hash base gate ds jobs locked Locked)as Unlock.
 set(out:=E.with_mutex locked(M.leave(B.mutex locked)who M.Released)).
 assert(Last:Step(state locked WaitReturned)NC.Unlocked(state out StopAgain))by(apply unlock;exact Unlock).
 exists out;split;[eapply more;[exact First|eapply more;[exact Last|constructor]]|split].
 - exact(preserved hash base gate ds jobs _ _ _ Last Locked).
 - split;[repeat split;reflexivity|split;[reflexivity|split;[reflexivity|]]].
   change(M.replace(M.threads(B.mutex locked))who M.Released who=M.Released);apply M.same.
Qed.
Theorem notified_resume hash base gate ds jobs s notifier answer mutex:
 Valid hash base gate ds jobs s Sleeping->
 Q.actors Packet(W.scheduler s)notifier=Q.Ready(SourceDeferredCallerProgram.Return answer)->
 M.wake who(B.mutex s)=Some mutex->forall acquired,M.acquire who mutex=Some acquired->
 exists out,Runs(state s Sleeping)[NC.Woken;NC.Acquired;NC.Unlocked](state out StopAgain) /\
 Valid hash base gate ds jobs out StopAgain /\ M.owner(B.mutex out)=None /\
 M.threads(B.mutex out)who=M.Released.
Proof.
 intros Before At Wake acquired Acquire.
 assert(Notice:Step(state s Sleeping)NC.Woken(state(E.with_mutex s mutex)Reacquiring))by
  (eapply wake_one;[exact At|exact Wake]).
 pose proof(preserved hash base gate ds jobs _ _ _ Notice Before)as Woken.
 destruct(resume hash base gate ds jobs(E.with_mutex s mutex)acquired Woken Acquire)
  as[out[Run[After[Frame[Count[Owner Released]]]]]].
 exists out;split;[eapply more;[exact Notice|exact Run]|split;[exact After|split;assumption]].
Qed.
Theorem notified_all_resume hash base gate ds jobs s notifier answer:
 Valid hash base gate ds jobs s Sleeping->
 Q.actors Packet(W.scheduler s)notifier=Q.Ready(SourceDeferredCallerProgram.Return answer)->
 forall acquired,M.acquire who(M.notify_all(B.mutex s))=Some acquired->
 exists out,Runs(state s Sleeping)[NC.Woken;NC.Acquired;NC.Unlocked](state out StopAgain) /\
 Valid hash base gate ds jobs out StopAgain /\ M.owner(B.mutex out)=None /\
 M.threads(B.mutex out)who=M.Released.
Proof.
 intros Before At acquired Acquire.
 assert(Notice:Step(state s Sleeping)NC.Woken
  (state(E.with_mutex s(M.notify_all(B.mutex s)))Reacquiring)).
 { eapply wake_all;[exact At|exact(proj2(proj2 Before))]. }
 pose proof(preserved hash base gate ds jobs _ _ _ Notice Before)as Woken.
 destruct(resume hash base gate ds jobs(E.with_mutex s(M.notify_all(B.mutex s)))acquired Woken Acquire)
  as[out[Run[After[Frame[Count[Owner Released]]]]]].
 exists out;split;[eapply more;[exact Notice|exact Run]|split;[exact After|split;assumption]].
Qed.
Theorem zero_decision_resources hash base gate ds jobs s:
 D.Resources who hash base gate ds jobs s 0->
 Valid hash base gate ds jobs(D.runtime(D.next who s 0))Sleeping.
Proof.
 intro Before;split;[exact(D.after_valid who hash base gate ds jobs s 0 Before)|split].
 - exists(Some 0);exact(proj1(proj2(proj2(proj2(proj2 Before))))).
 - change(M.replace(M.threads(B.mutex s))who M.Sleeping who=M.Sleeping);apply M.same.
Qed.
Theorem zero_decision_step hash base gate ds jobs s:
 D.Resources who hash base gate ds jobs s 0->
 P.threads(S.reference s)who=P.Returned(inl false)->
 P.threads(L.ref Packet(W.scheduler s))who=P.Returned(inl 0)->
 D.Step who(F.state s(F.Reading(L.DoneRead 0)))(D.next who s 0) /\
 Valid hash base gate ds jobs(D.runtime(D.next who s 0))Sleeping.
Proof.
 intros Before Stop Count;split.
 - eapply D.enabled;[exact Before|exact Stop|exact Count].
 - apply zero_decision_resources;exact Before.
Qed.

Section Semantics.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual before event after:Step before event after->
 Valid hash base gate ds jobs(runtime before)(phase before)->
 SourceSchedulerQueueActorAmbientExecution.Step Packet hash base gate ds jobs
  (W.scheduler(runtime before))(W.scheduler(runtime after)).
Proof.
 intro Run;destruct Run as[s notifier answer mutex At Wake|s notifier answer At Sleep|s mutex Acquire|s mutex Unlock];
 intros[Good[ReturnedBefore PhaseBefore]].
 - eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=O.Wake who)(who:=notifier)(answer:=answer);
   [exact At|exact I|exact Wake].
 - eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=O.NotifyAll)(who:=notifier)(answer:=answer);
   [exact At|exact I|reflexivity].
 - destruct ReturnedBefore as[answer At].
   eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=O.Acquire)(who:=who)(answer:=answer);
   [exact At|exact I|exact Acquire].
 - destruct ReturnedBefore as[answer At];destruct PhaseBefore as[Held[Inactive Transaction]].
   eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=O.Release)(who:=who)(answer:=answer);
   [exact At|exact Inactive|exact Unlock].
Qed.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem caller before event after:Step before event after->
 Valid hash base gate ds jobs(runtime before)(phase before)->
 C.Step W.Value mode fuel pins ds hash parts base gate jobs(W.common(runtime before))(W.common(runtime after)).
Proof.
 intros Run Before;pose proof(actual _ _ _ Run Before)as Actual.
 destruct Run;apply C.scheduler;eapply SourcePromiseCallerAmbient.one.
 all: first [exact Actual|reflexivity].
Qed.
End Semantics.
End Selected.
End SourceParallelWorkerWaitResumePhases.
Print Assumptions SourceParallelWorkerWaitResumePhases.zero_decision_step.
Print Assumptions SourceParallelWorkerWaitResumePhases.notified_resume.
Print Assumptions SourceParallelWorkerWaitResumePhases.notified_all_resume.
Print Assumptions SourceParallelWorkerWaitResumePhases.control_history.
Print Assumptions SourceParallelWorkerWaitResumePhases.caller.
