(** Resolver availability after locked scheduler reads is an invariant
    of the same actual runtime. No separate old-runtime history is needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelRuntimeMachine
 SourceParallelCallerMachine SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseSchedulerAvailability SourcePromisePhaseAvailability SourcePromiseCallerLockedRead
 SourcePromiseCallerAmbient SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourceParallelRuntimeCleanupState SourcePromiseResolverProgress SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelReadResolverAvailable.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Holds s:=SourcePromiseSchedulerAvailability.Holds
 (SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s)).
Theorem one before after:
 SourceParallelRuntimeReadMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 Holds before->Holds after.
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read];intro Before.
 - destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ Actual)as[Same|Caller].
   + unfold Holds;rewrite Same;exact Before.
   + destruct(SourcePromiseCallerScheduler.projected mode fuel pins ds hash parts base gate jobs _ _ Caller)as[Same|Step].
     * unfold Holds;rewrite Same;exact Before.
     * exact(SourcePromiseSchedulerAvailability.one mode fuel pins ds hash parts base gate jobs _ _
       (SourcePromiseClaimedScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Step)Before).
 - destruct Read as[caller[[physical[Call Caller]]After]];subst after caller;exact Before.
Qed.
Theorem history before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 Holds before->Holds after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized stride programs prefix after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->Holds after.
Proof. intro Prefix;eapply history;[exact Prefix|apply SourcePromiseSchedulerAvailability.initial]. Qed.
Theorem available stride programs prefix after owner:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix after->
 (forall key,SourcePromisePhaseAvailability.quiet
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner)key)->
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)(SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intros Prefix Quiet;eapply SourcePromisePhaseAvailability.all_available;[exact Quiet|exact(initialized stride programs prefix after Prefix owner)].
Qed.
End Program.
End SourceParallelReadResolverAvailable.
