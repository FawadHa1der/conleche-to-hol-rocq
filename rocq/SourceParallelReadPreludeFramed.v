(** The concrete stop/pop prelude is available after the extended runtime,
    retaining the same cursor and dependency-counter frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledStopRead SourceParallelRuntimeControlledPop SourceParallelReadPopFramed
 SourceParallelRuntimeNextReadyPrelude SourceParallelRuntimeSchedulerFrame
 SourceParallelRuntimeReadMachine SourceParallelReadCalls
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadPreludeFramed.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete stride programs prefix owner low high before previous:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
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
 exists after events choice,SourceParallelRuntimeNextReadyPrelude.Executed T ds hash base gate jobs owner low high before after events choice /\
 SourceParallelRuntimeSchedulerFrame.Frame T before after.
Proof.
 intros Prefix Available At Free Owner.
 destruct(SourceParallelReadCalls.stop_complete T mode fuel pins ds hash parts base gate jobs stride programs prefix owner before Prefix Available)
  as[read[stopped[Read Ready]]].
 destruct stopped.
 - exists read,[SourceSchedulerNextReadyControl.ReadStop true],(SourceSchedulerNextReadyControl.mkState low high(SourceSchedulerNextReadyControl.Returned None)).
   split.
   + exists read,true;split;[exact Read|repeat split;reflexivity].
   + exact(SourceParallelRuntimeSchedulerFrame.stop T owner before read true Read).
 - pose proof(SourceParallelRuntimeControlledStopRead.caller T owner before read false Read)as Caller.
   destruct(SourceParallelRuntimeControlledStopRead.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ Read)as[first First].
   assert(ReadValid:SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs read).
   { eapply(SourceParallelRuntimeReadMachine.history T mode fuel pins ds hash parts base gate jobs before first read);[apply SourceParallelRuntimeReadMachine.included;exact First|
      exact(SourceParallelRuntimeReadMachine.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)]. }
   destruct(SourceParallelReadPopFramed.complete T ds hash base gate jobs owner read previous
    ReadValid ltac:(rewrite Caller;exact At)ltac:(rewrite Caller;exact Free)ltac:(rewrite Caller;exact Owner))as[after[answer[Pop Frame]]].
   exists after,[SourceSchedulerNextReadyControl.ReadStop false;SourceSchedulerNextReadyControl.Popped answer],
    (SourceSchedulerNextReadyControl.mkState low high(match answer with None=>SourceSchedulerNextReadyControl.Cursor|Some key=>SourceSchedulerNextReadyControl.Returned(Some key)end)).
   split.
   + exists read,false;split;[exact Read|exists answer;split;[exact Pop|split;reflexivity]].
   + eapply SourceParallelRuntimeSchedulerFrame.trans;[exact(SourceParallelRuntimeSchedulerFrame.stop T owner before read false Read)|exact Frame].
Qed.
End Program.
End Result.
End SourceParallelReadPreludeFramed.
Print Assumptions SourceParallelReadPreludeFramed.complete.
