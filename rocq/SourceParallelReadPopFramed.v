(** The original selected pop call completes from the extended runtime
    invariant. Its actual implementation retains the same scheduler frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledPop SourceParallelRuntimeSchedulerFrame
 SourceParallelRuntimeReadMachine
 SourceSchedulerControlledPop SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerPhysical SourceParallelInstallBody SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol
 SourceDeferredCallerProgram SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceParallelReadPopFramed.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete owner before previous:
 SourceParallelRuntimeReadMachine.Valid T ds hash base gate jobs before->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return previous)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))=None->
 exists after answer,SourceParallelRuntimeControlledPop.Call T ds hash base gate jobs owner before after answer /\
 SourceParallelRuntimeSchedulerFrame.Frame T before after.
Proof.
 intros[Valid Pending]At Free Unowned.
 destruct(SourceSchedulerControlledPop.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _ previous
 Valid At Free Unowned)as[physical[answer[Pop[After[OutFree[Frame Owner]]]]]].
 exists(SourceParallelRuntimeControlledPop.changed T before physical),answer;split.
 - exists physical;split;[exact Pop|reflexivity].
 - exact(proj1 Frame).
Qed.
End Result.
End SourceParallelReadPopFramed.
Print Assumptions SourceParallelReadPopFramed.complete.
