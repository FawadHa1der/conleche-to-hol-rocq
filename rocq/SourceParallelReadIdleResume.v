(** A recorded notification leads to actual reacquisition and unlock
    when the mutex is available. The notification is an operational
    premise from the environment; no fairness or eventual wake is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadIdleControl SourceParallelReadCalls
 SourceParallelRuntimeReadMachine SourceParallelRuntimeIdleMutex SourceParallelCallerMachine
 SourceSchedulerControlledIdleResume SourceSchedulerControlledIdleMutex SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerIdleMutexActions SourceSchedulerMutex SourceDeferredCallerProgram SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadIdleResume.
Module I:=SourceParallelReadIdleControl.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module N:=SourceSchedulerNextReadyControl.
Module M:=SourceSchedulerMutex.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module AS:=SourceSchedulerQueueActorState.
Section Program.
Context(T:Type).
Definition WakeFrame owner before after:=
 MP.phase SourceParallelInstallBody.Packet owner(Q.shared T after)=M.Reacquiring /\
 M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T after))=
 M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before)) /\
 (forall observer,AS.actors SourceParallelInstallBody.Packet(Q.scheduler T after)observer=
  AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)observer).
Theorem wake_one owner notifier before after:
 SourceParallelRuntimeIdleMutex.Call T(SourceSchedulerIdleMutexActions.Wake owner)notifier before after->
 WakeFrame owner before after.
Proof.
 intros[physical[Call After]];destruct Call as[answer[mutex[At[Allowed[Run Physical]]]]];subst physical;subst after.
 change(M.wake owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before))=Some mutex)in Run;unfold M.wake in Run.
 destruct(M.threads(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before))owner)eqn:Phase;try discriminate.
 injection Run as Equal;subst mutex;split.
 - change(M.replace(M.threads(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before)))owner M.Reacquiring owner=M.Reacquiring);apply M.same.
 - split;[reflexivity|intro;reflexivity].
Qed.
Theorem wake_all owner notifier before after:
 MP.phase SourceParallelInstallBody.Packet owner(Q.shared T before)=M.Sleeping->
 SourceParallelRuntimeIdleMutex.Call T SourceSchedulerIdleMutexActions.NotifyAll notifier before after->
 WakeFrame owner before after.
Proof.
 intros Sleeping[physical[Call After]];destruct Call as[answer[mutex[At[Allowed[Run Physical]]]]];subst physical;subst after.
 cbn[SourceSchedulerIdleMutexActions.run]in Run;injection Run as Equal;subst mutex;split.
 - change(M.threads(M.notify_all(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before)))owner=M.Reacquiring).
   cbn[M.notify_all M.threads];change(M.threads(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before))owner=M.Sleeping)in Sleeping;rewrite Sleeping;reflexivity.
 - split;[reflexivity|intro;reflexivity].
Qed.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem notification owner low high before after:
 I.Step T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before N.Woken
  (N.mkState low high N.Reacquiring)after->WakeFrame owner before after.
Proof. intro Run;inversion Run;subst;[eapply wake_one;eassumption|eapply wake_all;eassumption]. Qed.
Theorem resume owner low high before answer:
 R.Valid T ds hash base gate jobs before->
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=AS.Ready(SourceDeferredCallerProgram.Return answer)->
 MP.phase SourceParallelInstallBody.Packet owner(Q.shared T before)=M.Reacquiring->
 M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->exists after,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Reacquiring)before
  [N.Acquired;N.Unlocked](N.mkState low high N.Stop)after /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T after).
Proof.
 intros[Physical Pending]At Phase Unowned.
 destruct(SourceSchedulerControlledIdleResume.complete SourceParallelInstallBody.Packet hash base gate ds jobs
  (Q.scheduler T before)owner answer Physical At Phase Unowned)
  as[locked[after[Acquire[Release[Valid[Returned[Free AfterUnowned]]]]]]].
 exists(Q.changed T(Q.changed T before locked)after);split.
 - eapply I.more.
   + apply I.reacquire;exists locked;split;[exact Acquire|reflexivity].
   + eapply I.more;[apply I.unlock;exists after;split;[exact Release|reflexivity]|constructor].
 - exact Free.
Qed.
Theorem notified_resume owner low high before middle answer:
 R.Valid T ds hash base gate jobs before->
 AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)owner=AS.Ready(SourceDeferredCallerProgram.Return answer)->
 M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 I.Step T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before N.Woken
  (N.mkState low high N.Reacquiring)middle->exists after,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before
  [N.Woken;N.Acquired;N.Unlocked](N.mkState low high N.Stop)after /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(Q.scheduler T after).
Proof.
 intros Before At Unowned Wake;destruct(notification owner low high before middle Wake)as[Phase[Owner Locals]].
 destruct(I.runtime_step T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ Wake)as[visits Actual].
 assert(Valid:R.Valid T ds hash base gate jobs middle)by(eapply R.history;[exact Actual|exact Before]).
 assert(AfterAt:AS.actors SourceParallelInstallBody.Packet(Q.scheduler T middle)owner=AS.Ready(SourceDeferredCallerProgram.Return answer))by(rewrite Locals;exact At).
 assert(AfterUnowned:M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T middle))=None)by(rewrite Owner;exact Unowned).
 destruct(resume owner low high middle answer Valid AfterAt Phase AfterUnowned)as[after[Rest Free]].
 exists after;split;[eapply I.more;[exact Wake|exact Rest]|exact Free].
Qed.
End Program.
End SourceParallelReadIdleResume.
Print Assumptions SourceParallelReadIdleResume.notified_resume.
