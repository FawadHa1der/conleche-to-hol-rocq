(** Locked scheduler reads preserve the actual promise history. The
    initialized extended runtime therefore supplies the promise validity
    required by the literal stop-and-resolve cleanup walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeCleanupState SourceParallelReadGlobalTrace SourcePromiseFineGlobalExecution
 SourcePromiseFineGlobalTrace SourcePromiseArrayHistory SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelReadPromiseState.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem progress before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot
 (SourceParallelRuntimeCleanupState.slots T before)(SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intro Run;destruct(SourceParallelReadGlobalTrace.projected T mode fuel pins ds hash parts base gate jobs _ _ _ Run)as[actual[Trace Members]].
 exact(SourcePromiseFineGlobalTrace.progress mode fuel pins ds hash parts _ _ _ Trace).
Qed.
Theorem initialized stride programs prefix after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot(SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intro Prefix.
 exact(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot _ _
  (progress _ _ _ Prefix)(SourcePromiseArrayHistory.initial SourceDeferredPromiseLookup.Slot(length ds)))).
Qed.
End Program.
End SourceParallelReadPromiseState.
