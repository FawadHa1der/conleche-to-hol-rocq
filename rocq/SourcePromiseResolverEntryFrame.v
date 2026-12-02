(** Actual successful tryTake reaches the resolver with its own original
    promise, even after interleaved checking. Its real resolver invocation
    is therefore available without assuming an idle final promise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseTakeFreshReturned
 SourcePromiseClaimAcquired SourcePromiseClaimedScheduler SourcePromiseClaimedInterleave SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseForeignFreshClaim SourceParallelInstallBody
 SourcePromiseProtocol SourcePromiseArrayHistory SourcePromiseForeignScheduler SourcePromiseFineGlobalExecution
 SourceDeferredPromiseLookup SourceDiagnosticWorkerResult ExportRoundsSet.
From ConLeche Require Import SourcePromiseClaimedResolverEntry SourcePromiseResolverFootprint.
Unset Implicit Arguments.
Module SourcePromiseResolverEntryFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem invoked before claimed computed result:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared claimed)computed->
 SourcePromiseFineSchedulerExecution.workers computed owner=SourcePromiseFinePhase.Resolve key result->
 exists out,SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs computed out /\
 SourcePromiseFineSchedulerExecution.workers out owner=SourcePromiseFinePhase.Active key result /\
 SourcePromiseFineSchedulerExecution.records out=SourcePromiseFineSchedulerExecution.records computed /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body out))key=Some
  (SourcePromiseProtocol.update SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)owner
   (SourcePromiseProtocol.Fast SourceDeferredPromiseLookup.Slot(Some(SourceDiagnosticWorkerResult.slotOfRes result)))) /\ SourcePromiseResolverFootprint.Frame computed out.
Proof.
 intros Prefix Call Query Phase.
 destruct(SourcePromiseClaimedResolverEntry.retained mode fuel pins ds hash parts base gate jobs owner key before claimed computed Prefix Call Query)as[Held Fresh].
 set(next:=SourcePromiseProtocol.update SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)owner
   (SourcePromiseProtocol.Fast SourceDeferredPromiseLookup.Slot(Some(SourceDiagnosticWorkerResult.slotOfRes result)))).
 set(promises:=ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body computed))key next).
 exists(SourcePromiseFineSchedulerExecution.working computed owner promises(SourcePromiseFinePhase.Active key result));split.
 - apply SourcePromiseClaimedScheduler.worker;split.
   + rewrite Phase;eapply SourcePromiseFinePhase.invoke;[exact Fresh|reflexivity].
   + unfold SourcePromiseClaimedPhase.Allowed;rewrite Phase;exact Held.
 - split.
   + change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers computed)owner(SourcePromiseFinePhase.Active key result)owner=SourcePromiseFinePhase.Active key result).
     unfold SourcePromiseFineGlobalExecution.replace;rewrite PeanoNat.Nat.eqb_refl;reflexivity.
   + split;[reflexivity|split;[eapply SourcePromiseArrayHistory.same;exact Fresh|apply SourcePromiseResolverFootprint.working]].
Qed.
End Program.
End SourcePromiseResolverEntryFrame.
