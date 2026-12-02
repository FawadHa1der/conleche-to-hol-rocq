(** An actual notification followed by acquisition of the available
    mutex restores the complete nextReady entry conditions. No wakeup
    is inferred from sleeping, and no fairness premise is introduced. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadNextReadyReturn SourceParallelReadIdleReady
 SourceParallelReadIdleResume SourceParallelReadIdleControl SourceParallelReadIdleGlobalFrame
 SourceParallelReadCursorAvailability SourceParallelReadCalls SourceParallelRuntimeReadMachine
 SourceParallelRuntimeIdleMutex SourceParallelCallerMachine SourceParallelRuntimeCursorBranch
 SourceSchedulerControlledIdleResume SourceSchedulerQueueActorState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorIdlePathFramed SourceSchedulerControlledIdleExit SourceSchedulerLocalCursor
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyIdleTrace SourceSchedulerMutex
 SourceTypedRefGetCall SourceDeferredCallerProgram SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadResumeReady.
Module R:=SourceParallelRuntimeReadMachine.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module E:=SourceParallelReadNextReadyReturn.
Module A:=SourceParallelReadCursorAvailability.
Module F:=SourceParallelReadIdleGlobalFrame.
Module I:=SourceParallelReadIdleControl.
Module N:=SourceSchedulerNextReadyControl.
Module IT:=SourceSchedulerNextReadyIdleTrace.
Module AS:=SourceSchedulerQueueActorState.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module M:=SourceSchedulerMutex.
Section Program.
Context(T:Type).
Definition Prepared owner low high s:=SourceTypedRefGetCall.Available bool unit owner(C.stop T s) /\
 exists answer,AS.actors SourceParallelInstallBody.Packet(Q.scheduler T s)owner=AS.Ready(SourceDeferredCallerProgram.Return answer) /\
 M.owner(MP.mutex SourceParallelInstallBody.Packet(Q.shared T s))=None /\ A.Ready T owner s /\
 SourceSchedulerLocalCursor.blocks(SourceParallelRuntimeCursorBranch.cursor T s)owner=(low,high).
Theorem mutex_stop operation owner before after:SourceParallelRuntimeIdleMutex.Call T operation owner before after->
 C.stop T after=C.stop T before.
Proof. intros[physical[Call After]];subst after;reflexivity. Qed.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem idle stride programs prefix owner low high before:
 R.Trace T mode fuel pins ds hash parts base gate jobs(C.initial T ds hash base gate jobs stride programs)prefix before->
 E.Ready T owner low high before->exists after stopped count,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Request)before
  (IT.events stopped count)(IT.endpoint low high count)after /\
 Prepared owner low high after /\
 MP.phase SourceParallelInstallBody.Packet owner(Q.shared T after)=
 SourceSchedulerControlledIdleExit.result_phase(SourceSchedulerQueueActorIdlePathFramed.sleeping count).
Proof.
 intros Prefix[Stop[answer[At[Free[Unowned[Available Block]]]]]].
 destruct(SourceParallelReadIdleReady.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner low high before answer
  Prefix Stop At Free Unowned)as[after[stopped[count[Run[Phase[AfterStop[[returned AfterAt]AfterOwner]]]]]]].
 exists after,stopped,count;split;[exact Run|split;[|exact Phase]].
 split;[exact AfterStop|exists returned;split;[exact AfterAt|split;[exact AfterOwner|split]]].
 - exact(F.idle_ready T ds hash base gate jobs owner owner _ _ _ _ _ Run Available).
 - rewrite(F.idle_block T ds hash base gate jobs owner _ _ _ _ _ Run owner);exact Block.
Qed.
Theorem resume owner low high before:
 R.Valid T ds hash base gate jobs before->Prepared owner low high before->
 MP.phase SourceParallelInstallBody.Packet owner(Q.shared T before)=M.Reacquiring->exists after,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Reacquiring)before
  [N.Acquired;N.Unlocked](N.mkState low high N.Stop)after /\ E.Ready T owner low high after.
Proof.
 intros[Physical Pending][Stop[answer[At[Unowned[Available Block]]]]]Phase.
 destruct(SourceSchedulerControlledIdleResume.complete SourceParallelInstallBody.Packet hash base gate ds jobs
  (Q.scheduler T before)owner answer Physical At Phase Unowned)
  as[locked[physical[Acquire[Release[Valid[Returned[Free AfterUnowned]]]]]]].
 set(after:=Q.changed T(Q.changed T before locked)physical).
 assert(Run:I.Runs T ds hash base gate jobs owner(N.mkState low high N.Reacquiring)before
  [N.Acquired;N.Unlocked](N.mkState low high N.Stop)after).
 { eapply I.more;[apply I.reacquire;exists locked;split;[exact Acquire|reflexivity]|].
   eapply I.more;[apply I.unlock;exists physical;split;[exact Release|reflexivity]|constructor]. }
 exists after;split;[exact Run|split;[exact Stop|exists answer;split;[exact Returned|split;[exact Free|split;[exact AfterUnowned|split]]]]].
 - exact(F.idle_ready T ds hash base gate jobs owner owner _ _ _ _ _ Run Available).
 - rewrite(F.idle_block T ds hash base gate jobs owner _ _ _ _ _ Run owner);exact Block.
Qed.
Theorem notified owner low high before middle:
 R.Valid T ds hash base gate jobs before->Prepared owner low high before->
 I.Step T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before N.Woken
  (N.mkState low high N.Reacquiring)middle->exists after,
 I.Runs T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before
  [N.Woken;N.Acquired;N.Unlocked](N.mkState low high N.Stop)after /\ E.Ready T owner low high after.
Proof.
 intros Valid[Stop[answer[At[Unowned[Available Block]]]]]Wake.
 destruct(SourceParallelReadIdleResume.notification T ds hash base gate jobs owner low high before middle Wake)as[Phase[Owner Locals]].
 assert(WakeRun:I.Runs T ds hash base gate jobs owner(N.mkState low high N.Sleeping)before
  [N.Woken](N.mkState low high N.Reacquiring)middle)by(eapply I.more;[exact Wake|constructor]).
 destruct(I.runtime_step T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ Wake)as[visits Actual].
 assert(MiddleValid:R.Valid T ds hash base gate jobs middle).
 { eapply(R.history T mode fuel pins ds hash parts base gate jobs before visits middle);[exact Actual|exact Valid]. }
 assert(SameStop:C.stop T middle=C.stop T before).
 { inversion Wake;subst;eapply mutex_stop;eassumption. }
 assert(MiddleReady:Prepared owner low high middle).
 { split;[rewrite SameStop;exact Stop|exists answer;split;[rewrite Locals;exact At|split;[rewrite Owner;exact Unowned|split]]].
   - exact(F.idle_ready T ds hash base gate jobs owner owner _ _ _ _ _ WakeRun Available).
   - rewrite(F.idle_block T ds hash base gate jobs owner _ _ _ _ _ WakeRun owner);exact Block. }
 destruct(resume owner low high middle MiddleValid MiddleReady Phase)as[after[Rest Ready]].
 exists after;split;[eapply I.more;[exact Wake|exact Rest]|exact Ready].
Qed.
End Program.
End SourceParallelReadResumeReady.
Print Assumptions SourceParallelReadResumeReady.idle.
Print Assumptions SourceParallelReadResumeReady.notified.
