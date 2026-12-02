(** A selected scheduler mutex instruction executes in the same runtime
    as stop reads, record calls and cursor selection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerControlledIdleMutex SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourceParallelInstallBody SourceParallelRuntimeSchedulerFrame SourceParallelRuntimeControlledPop.
Unset Implicit Arguments.
Module SourceParallelRuntimeIdleMutex.
Section Result.
Context(T:Type).
Definition Call operation owner before after:=exists physical,
 SourceSchedulerControlledIdleMutex.Call SourceParallelInstallBody.Packet operation owner
 (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))physical /\
 after=SourceParallelRuntimeControlledPop.changed T before physical.
Theorem frame operation owner before after:Call operation owner before after->
 SourceParallelRuntimeSchedulerFrame.Frame T before after.
Proof.
 intros[physical[Run After]];subst after.
 exact(proj1(proj1(SourceSchedulerControlledIdleMutex.frame SourceParallelInstallBody.Packet operation owner _ _ Run))).
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual operation owner before after:Call operation owner before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[physical[Run After]].
 pose proof(SourceSchedulerControlledIdleMutex.actual SourceParallelInstallBody.Packet hash base gate ds jobs operation owner _ _ Run)as Records.
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Records(SourceParallelCallerMachine.caller T before)eq_refl)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Actual].
 exists visits;rewrite After;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Actual).
Qed.
End Program.
End Result.
End SourceParallelRuntimeIdleMutex.
Print Assumptions SourceParallelRuntimeIdleMutex.actual.
Print Assumptions SourceParallelRuntimeIdleMutex.frame.
