(** Initialized common execution establishes resolver availability whenever
    the caller has no active worker resolver. The surrounding task control
    must still establish its reached worker phase. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSchedulerAvailability SourcePromisePhaseAvailability
 SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeCleanupState
 SourcePromiseResolverProgress SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeResolverAvailable.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem invariant stride programs prefix after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->
 SourcePromiseSchedulerAvailability.Holds(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)).
Proof.
 intro Prefix;pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Callers.
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Callers)as[visits Claimed].
 eapply SourcePromiseSchedulerAvailability.initialized;exact(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ Claimed)).
Qed.
Theorem available stride programs prefix after owner:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->
 (forall key,SourcePromisePhaseAvailability.quiet
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner)key)->
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)(SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intros Prefix Quiet;eapply SourcePromisePhaseAvailability.all_available;[exact Quiet|exact(invariant stride programs prefix after Prefix owner)].
Qed.
Theorem idle stride programs prefix after owner:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner=SourcePromiseFinePhase.Idle->
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)(SourceParallelRuntimeCleanupState.slots T after).
Proof. intros Prefix Idle;eapply available;[exact Prefix|intro key;rewrite Idle;exact I]. Qed.
End Program.
End Result.
End SourceParallelRuntimeResolverAvailable.
Print Assumptions SourceParallelRuntimeResolverAvailable.available.
