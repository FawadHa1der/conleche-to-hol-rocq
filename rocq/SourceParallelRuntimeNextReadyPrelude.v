(** The first nextReady iteration executes stop.get, then popDeferred
    exactly on the false branch. The source control trace and returned
    choice follow from these actual replies in one common runtime. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledStopRead SourceParallelRuntimeControlledPop
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeNextReadyPrelude.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Executed owner low high before after events choice:=exists read stopped,
 SourceParallelRuntimeControlledStopRead.Call T owner before read stopped /\
 if stopped then after=read /\ events=[SourceSchedulerNextReadyControl.ReadStop true] /\
  choice=SourceSchedulerNextReadyControl.mkState low high(SourceSchedulerNextReadyControl.Returned None)
 else exists answer,SourceParallelRuntimeControlledPop.Call T ds hash base gate jobs owner read after answer /\
  events=[SourceSchedulerNextReadyControl.ReadStop false;SourceSchedulerNextReadyControl.Popped answer] /\
  choice=SourceSchedulerNextReadyControl.mkState low high(match answer with
   |None=>SourceSchedulerNextReadyControl.Cursor|Some key=>SourceSchedulerNextReadyControl.Returned(Some key)end).
Theorem control owner low high before after events choice:Executed owner low high before after events choice->
 SourceSchedulerNextReadyTrace.Runs(length ds)(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)events choice.
Proof.
 intros[read[stopped[Read Rest]]];destruct stopped.
 - destruct Rest as[After[Events Choice]];subst events choice;apply SourceSchedulerNextReadyTrace.one;reflexivity.
 - destruct Rest as[answer[Pop[Events Choice]]];subst events choice.
   eapply SourceSchedulerNextReadyTrace.two;[reflexivity|destruct answer;reflexivity].
Qed.
Theorem actual owner low high before after events choice:Executed owner low high before after events choice->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[read[stopped[Read Rest]]].
 destruct(SourceParallelRuntimeControlledStopRead.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
 destruct stopped.
 - destruct Rest as[After _];subst after;exists first;exact First.
 - destruct Rest as[answer[Pop _]].
   destruct(SourceParallelRuntimeControlledPop.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ Pop)as[last Last].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
   exists visits;exact Actual.
Qed.
Theorem complete stride programs prefix owner low high before previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))owner=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet
  (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))=None->
 exists after events choice,Executed owner low high before after events choice.
Proof.
 intros Prefix Available At Free Owner.
 destruct(SourceParallelRuntimeControlledStopRead.complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner before Prefix Available)
  as[read[stopped[Read Ready]]].
 destruct stopped.
 - exists read,[SourceSchedulerNextReadyControl.ReadStop true],(SourceSchedulerNextReadyControl.mkState low high(SourceSchedulerNextReadyControl.Returned None)).
   exists read,true;split;[exact Read|repeat split;reflexivity].
 - pose proof(SourceParallelRuntimeControlledStopRead.caller T owner before read false Read)as Caller.
   destruct(SourceParallelRuntimeControlledStopRead.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
   destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(SourceParallelRuntimeControlledPop.complete T mode fuel pins ds hash parts base gate jobs stride programs joined owner read previous
    Initialized ltac:(rewrite Caller;exact At)ltac:(rewrite Caller;exact Free)ltac:(rewrite Caller;exact Owner))as[after[answer Pop]].
   exists after,[SourceSchedulerNextReadyControl.ReadStop false;SourceSchedulerNextReadyControl.Popped answer],
    (SourceSchedulerNextReadyControl.mkState low high(match answer with None=>SourceSchedulerNextReadyControl.Cursor|Some key=>SourceSchedulerNextReadyControl.Returned(Some key)end)).
   exists read,false;split;[exact Read|exists answer;split;[exact Pop|split;reflexivity]].
Qed.
End Program.
End Result.
End SourceParallelRuntimeNextReadyPrelude.
Print Assumptions SourceParallelRuntimeNextReadyPrelude.control.
Print Assumptions SourceParallelRuntimeNextReadyPrelude.actual.
Print Assumptions SourceParallelRuntimeNextReadyPrelude.complete.
