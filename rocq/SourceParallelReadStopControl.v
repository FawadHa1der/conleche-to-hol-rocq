(** Actual stop-flag and contended scheduler notification execute after
    locked worker reads. Physical validity is derived from the extended
    runtime; no prefix of the older free-read-only runtime is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeStopControl SourceSchedulerStopControl
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeReadMachine
 SourceParallelReadTrace SourceParallelRuntimeControlledStopFlag SourcePromiseCallerAmbient
 SourcePromiseCallerPhysical SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelReadStopControl.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem notify_actual stride programs prefix owner before after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControl.Notify T ds hash base gate jobs owner before after->exists visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[physical[Call Frame]].
 pose proof(proj1(SourceParallelRuntimeReadMachine.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix))as Valid.
 pose proof(proj1(SourceSchedulerStopControl.actual SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ Call Valid))as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;apply(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs).
 exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem actual stride programs prefix owner before after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControl.Sync T ds hash base gate jobs owner before after->exists visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix[flagged[Flag NotifyRun]].
 destruct(SourceParallelRuntimeControlledStopFlag.actual T mode fuel pins ds hash parts base gate jobs owner _ _ Flag)as[first Original].
 pose proof(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Original)as First.
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
 destruct(notify_actual stride programs joined owner _ _ Initialized NotifyRun)as[last Last].
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
 exists visits;exact Actual.
Qed.
End Program.
End SourceParallelReadStopControl.
