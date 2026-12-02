(** The literal stop flag and scheduler synchronization use one common
    runtime, including finite foreign scheduler steps while acquiring the
    lock. These steps preserve publication records at each instruction.
    Completed synchronization is lifted into actual runtime execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerStopControl SourceSchedulerStopControlProgress
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceParallelRuntimeControlledStopFlag SourceParallelRuntimeControlledStopSync
 SourceParallelRuntimeControlledStopNotify SourceParallelRuntimeCleanupState
 SourcePromiseCallerAmbient SourcePromiseCallerPhysical SourcePromiseCallerScheduler
 SourceSchedulerQueueActorState SourceSchedulerMutex SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelRuntimeStopControl.
Section Result.
Context(T:Type).
Definition changed before physical:=SourceParallelCallerMachine.scheduled T before
 (SourcePromiseCallerAmbient.scheduled(SourceParallelCallerMachine.caller T before)physical).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Notify owner before after:=exists physical,
 SourceSchedulerStopControl.Call SourceParallelInstallBody.Packet hash base gate ds jobs owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical /\
 after=changed before physical.
Definition Sync owner before after:=exists flagged,
 SourceParallelRuntimeControlledStopFlag.Call T owner before flagged /\ Notify owner flagged after.
Theorem notify_actual stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Notify owner before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[physical[Call Frame]].
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Valid.
 pose proof(proj1(SourceSchedulerStopControl.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ Call Valid))as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem actual stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Sync owner before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[flagged[Flag NotifyRun]].
 destruct(SourceParallelRuntimeControlledStopFlag.actual T mode fuel pins ds hash parts base gate jobs owner _ _ Flag)as[first First].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
 destruct(notify_actual stride programs joined owner _ _ Initialized NotifyRun)as[last Last].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
Theorem slots owner before after:Sync owner before after->
 SourceParallelRuntimeCleanupState.slots T after=SourceParallelRuntimeCleanupState.slots T before.
Proof.
 intros[flagged[Flag[physical[NotifyRun Frame]]]];rewrite Frame.
 change(SourceParallelRuntimeCleanupState.slots T flagged=SourceParallelRuntimeCleanupState.slots T before).
 unfold SourceParallelRuntimeCleanupState.slots.
 rewrite(SourceParallelRuntimeControlledStopFlag.caller T owner before flagged Flag);reflexivity.
Qed.
Theorem stopped owner before after:Sync owner before after->
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.stop T after)=Some true.
Proof.
 intros[flagged[Flag[physical[NotifyRun Frame]]]];rewrite Frame.
 exact(proj1(SourceParallelRuntimeControlledStopFlag.written T owner _ _ Flag)).
Qed.
Theorem awake stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Sync owner before after->forall observer,
 SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex SourceParallelInstallBody.Packet
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)))observer<>SourceSchedulerMutex.Sleeping.
Proof.
 intros Prefix[flagged[Flag[physical[Call Frame]]]].
 destruct(SourceParallelRuntimeControlledStopFlag.actual T mode fuel pins ds hash parts base gate jobs owner _ _ Flag)as[first First].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T flagged)(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Initialized))as Valid.
 rewrite Frame;exact(proj2(SourceSchedulerStopControl.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ Call Valid)).
Qed.
Theorem existing owner before after:
 SourceParallelRuntimeControlledStopSync.Executed T owner before after->Sync owner before after.
Proof.
 intros[flagged[Flag[physical[Call Frame]]]].
 exists flagged;split;[exact Flag|exists physical;split;[eapply SourceSchedulerStopControlProgress.existing;exact Call|exact Frame]].
Qed.
End Program.
End Result.
End SourceParallelRuntimeStopControl.
Print Assumptions SourceParallelRuntimeStopControl.actual.
Print Assumptions SourceParallelRuntimeStopControl.awake.
Print Assumptions SourceParallelRuntimeStopControl.existing.
