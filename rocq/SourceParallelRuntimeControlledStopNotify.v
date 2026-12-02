(** Lift the literal uncontended stop mutex/notification sequence into the
    common caller runtime. Every intermediate record-array frame is proved
    from its primitive calls; no ambient-history certificate is supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerAmbient
 SourceSchedulerControlledStopNotify SourceSchedulerQueueActorState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledStopNotify.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Definition Call owner before after:=exists physical,
 SourceSchedulerControlledStopNotify.Call SourceParallelInstallBody.Packet owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical /\ after=changed before physical.
Theorem frame owner before after:Call owner before after->
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[physical[Run Frame]];rewrite Frame;repeat split;reflexivity. Qed.
Theorem wakes owner before after:Call owner before after->
 forall observer,SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet observer
 (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))<>SourceSchedulerMutex.Sleeping.
Proof.
 intros[physical[Run Frame]];rewrite Frame.
 exact(proj2(proj2(SourceSchedulerControlledStopNotify.wakes SourceParallelInstallBody.Packet owner _ _ Run))).
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Call owner before after->exists visits,SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[physical[Call Frame]].
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 pose proof(SourceSchedulerControlledStopNotify.records SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ Valid Call)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
End Program.
Theorem complete owner before answer:
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free
 (SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet
  (SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))))=None->
 exists after,Call owner before after.
Proof.
 intros Actor Phase Free.
 destruct(SourceSchedulerControlledStopNotify.complete SourceParallelInstallBody.Packet owner _ answer Actor Phase Free)as[physical Call].
 exists(changed before physical);exists physical;split;[exact Call|reflexivity].
Qed.
End Result.
End SourceParallelRuntimeControlledStopNotify.
Print Assumptions SourceParallelRuntimeControlledStopNotify.actual.
Print Assumptions SourceParallelRuntimeControlledStopNotify.wakes.
