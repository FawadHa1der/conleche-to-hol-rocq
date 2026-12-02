(** The idle branch is selected by the literal nextReady control state.
    Each event retains the actual call that produced it. A wake is an
    explicit notification operation, never a liveness assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelReadCalls
 SourceParallelRuntimeIdleMutex SourceParallelRuntimeControlledStopRead SourceParallelCallerMachine
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourceSchedulerIdleMutexActions
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceParallelInstallBody.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadIdleControl.
Module N:=SourceSchedulerNextReadyControl.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceSchedulerIdleMutexActions.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step(owner:nat):N.State->SourceParallelCallerMachine.State T->N.Event->N.State->SourceParallelCallerMachine.State T->Prop:=
 |request:forall low high before after,
  SourceParallelRuntimeIdleMutex.Call T M.Request owner before after->
  Step owner(N.mkState low high N.Request)before N.Requested(N.mkState low high N.Acquiring)after
 |acquire:forall low high before after,
  SourceParallelRuntimeIdleMutex.Call T M.Acquire owner before after->
  Step owner(N.mkState low high N.Acquiring)before N.Acquired(N.mkState low high N.LockedStop)after
 |stop:forall low high before after stopped,
  SourceParallelRuntimeControlledStopRead.Call T owner before after stopped->
  Step owner(N.mkState low high N.LockedStop)before(N.ReadStop stopped)
   (N.mkState low high(if stopped then N.Unlock else N.LockedCount))after
 |count:forall low high before after value,
  R.Held T owner before->R.Read T ds hash base gate jobs owner before after value->
  Step owner(N.mkState low high N.LockedCount)before(N.ReadCount value)
   (N.mkState low high(if value=?0 then N.Wait else N.Unlock))after
 |wait:forall low high before after,
  SourceParallelRuntimeIdleMutex.Call T M.Wait owner before after->
  Step owner(N.mkState low high N.Wait)before N.Waited(N.mkState low high N.Sleeping)after
 |wake_one:forall low high notifier before after,
  SourceParallelRuntimeIdleMutex.Call T(M.Wake owner)notifier before after->
  Step owner(N.mkState low high N.Sleeping)before N.Woken(N.mkState low high N.Reacquiring)after
 |wake_all:forall low high notifier before after,
  SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner
   (SourceParallelReadCalls.shared T before)=SourceSchedulerMutex.Sleeping->
  SourceParallelRuntimeIdleMutex.Call T M.NotifyAll notifier before after->
  Step owner(N.mkState low high N.Sleeping)before N.Woken(N.mkState low high N.Reacquiring)after
 |reacquire:forall low high before after,
  SourceParallelRuntimeIdleMutex.Call T M.Acquire owner before after->
  Step owner(N.mkState low high N.Reacquiring)before N.Acquired(N.mkState low high N.Unlock)after
 |unlock:forall low high before after,
  SourceParallelRuntimeIdleMutex.Call T M.Release owner before after->
  Step owner(N.mkState low high N.Unlock)before N.Unlocked(N.mkState low high N.Stop)after.
Inductive Runs(owner:nat):N.State->SourceParallelCallerMachine.State T->list N.Event->N.State->SourceParallelCallerMachine.State T->Prop:=
 |done:forall control machine,Runs owner control machine[]control machine
 |more:forall control before event next middle events final after,
  Step owner control before event next middle->Runs owner next middle events final after->
  Runs owner control before(event::events)final after.
Theorem control_step owner control before event next after:
 Step owner control before event next after->N.advance(length ds)control event=Some next.
Proof. intro Run;destruct Run;reflexivity. Qed.
Theorem runtime_step owner control before event next after:
 Step owner control before event next after->exists visits,
 R.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run.
 all: try solve[
  destruct(SourceParallelRuntimeIdleMutex.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ H)as[visits Actual];
  exists visits;apply R.included;exact Actual].
 - destruct(SourceParallelRuntimeControlledStopRead.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ H)as[visits Actual].
   exists visits;apply R.included;exact Actual.
 - exists[before;after];eapply R.more;[eapply R.locked_read;[exact H|exact H0]|constructor].
 - destruct(SourceParallelRuntimeIdleMutex.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ H0)as[visits Actual].
   exists visits;apply R.included;exact Actual.
Qed.
Theorem control owner control before events next after:
 Runs owner control before events next after->SourceSchedulerNextReadyTrace.Runs(length ds)control events next.
Proof. intro Run;induction Run;[constructor|eapply SourceSchedulerNextReadyTrace.more;[eapply control_step;exact H|exact IHRun]]. Qed.
Theorem runtime owner control before events next after:
 Runs owner control before events next after->exists visits,
 R.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run.
 - exists[machine];constructor.
 - destruct(runtime_step _ _ _ _ _ _ H)as[first First];destruct IHRun as[last Last].
   eapply SourceParallelReadCalls.append;[exact First|exact Last].
Qed.
Theorem short_circuit owner low high before event next after:
 Step owner(N.mkState low high N.LockedStop)before event next after->
 exists stopped,event=N.ReadStop stopped /\ next=N.mkState low high(if stopped then N.Unlock else N.LockedCount).
Proof. intro Run;inversion Run;subst;eexists;split;reflexivity. Qed.
Theorem sleeping_requires_operation owner low high before event next after:
 Step owner(N.mkState low high N.Sleeping)before event next after->
 exists notifier,
 SourceParallelRuntimeIdleMutex.Call T(M.Wake owner)notifier before after \/
 SourceParallelRuntimeIdleMutex.Call T M.NotifyAll notifier before after.
Proof. intro Run;inversion Run;subst;[eexists;left;eassumption|eexists;right;eassumption]. Qed.
End Program.
End SourceParallelReadIdleControl.
Print Assumptions SourceParallelReadIdleControl.runtime.
Print Assumptions SourceParallelReadIdleControl.control.
