(** Construct the actual selected pop call and retain the scheduler frame
    established by its read/lock/remove/subtract/unlock implementation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeControlledPop SourceParallelRuntimeSchedulerFrame
 SourceSchedulerControlledPop SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerPhysical SourceParallelInstallBody SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol
 SourceDeferredCallerProgram SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceParallelRuntimePopFramed.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete stride programs prefix owner before previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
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
 intros Prefix At Free Unowned.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 destruct(SourceSchedulerControlledPop.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _ previous
 Valid At Free Unowned)as[physical[answer[Pop[After[OutFree[Frame Owner]]]]]].
 exists(SourceParallelRuntimeControlledPop.changed T before physical),answer;split.
 - exists physical;split;[exact Pop|reflexivity].
 - exact(proj1 Frame).
Qed.
End Result.
End SourceParallelRuntimePopFramed.
Print Assumptions SourceParallelRuntimePopFramed.complete.
