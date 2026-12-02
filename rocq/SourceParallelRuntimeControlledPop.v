(** The literal nextReady queue pop runs in the common worker runtime.
    Its selected commands determine the returned option; the generic
    runtime trace and per-step record frames are derived from those commands. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerControlledPop SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceParallelInstallBody SourceDeferredCallerProgram SourceParallelRuntimeCleanupState.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledPop.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call owner before after answer:=exists physical,
 SourceSchedulerControlledPop.Call SourceParallelInstallBody.Packet hash base gate ds jobs owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical answer /\
 after=changed before physical.
Theorem actual owner before after answer:Call owner before after answer->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[physical[Pop Frame]].
 pose proof(SourceSchedulerControlledPop.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ _ Pop)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem frame owner before after answer:Call owner before after answer->
 SourceParallelRuntimeCleanupState.slots T after=SourceParallelRuntimeCleanupState.slots T before /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[physical[Pop Frame]];rewrite Frame;repeat split;reflexivity. Qed.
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
 exists after answer,Call owner before after answer.
Proof.
 intros Prefix At Free Owner.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 destruct(SourceSchedulerControlledPop.complete SourceParallelInstallBody.Packet hash base gate ds jobs owner _ previous
  Valid At Free Owner)as[physical[answer[Pop Rest]]].
 exists(changed before physical),answer;exists physical;split;[exact Pop|reflexivity].
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledPop.
Print Assumptions SourceParallelRuntimeControlledPop.actual.
Print Assumptions SourceParallelRuntimeControlledPop.complete.
