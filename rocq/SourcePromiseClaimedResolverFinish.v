(** Construct the real resolver completion after the successful source
    claim and interleaved computation. The resolved payload is the reached
    worker result; no supplied published slot or successful reply is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseClaimedResolverEntry
 SourcePromiseClaimedResolverTicks SourcePromiseClaimedScheduler SourcePromiseClaimedInterleave SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourceParallelInstallBody
 SourcePromiseProtocol SourcePromiseAtomic SourceDeferredPromiseLookup SourceDiagnosticWorkerResult.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseClaimedResolverFinish.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem completed before claimed computed result:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared claimed)computed->
 SourcePromiseFineSchedulerExecution.workers computed owner=SourcePromiseFinePhase.Resolve key result->
 exists visits after cell,SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs computed visits after /\
 SourcePromiseFineSchedulerExecution.workers after owner=SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result) /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body after))key=Some cell /\
 SourcePromiseProtocol.stored SourceDeferredPromiseLookup.Slot cell=Some(Some(SourceDiagnosticWorkerResult.slotOfRes result)) /\
 SourcePromiseProtocol.mutex SourceDeferredPromiseLookup.Slot cell=None /\
 SourcePromiseProtocol.threads SourceDeferredPromiseLookup.Slot cell owner=SourcePromiseProtocol.Done SourceDeferredPromiseLookup.Slot.
Proof.
 intros Prefix Call Query Phase.
 destruct(SourcePromiseClaimedResolverEntry.retained mode fuel pins ds hash parts base gate jobs owner key before claimed computed Prefix Call Query)as[Held Fresh].
 destruct(SourcePromiseClaimedResolverEntry.invoked mode fuel pins ds hash parts base gate jobs owner key before claimed computed result Prefix Call Query Phase)
 as[start[Invoke[Active[Records At]]]].
 destruct(SourcePromiseAtomic.completes SourceDeferredPromiseLookup.Slot owner
  (Some(SourceDiagnosticWorkerResult.slotOfRes result))(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)
  eq_refl(or_introl eq_refl))as[last[Run[Stored[Unlocked Done]]]].
 change(SourcePromiseAtomic.drive SourceDeferredPromiseLookup.Slot 5 owner
  (SourcePromiseProtocol.update SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)owner
   (SourcePromiseProtocol.Fast SourceDeferredPromiseLookup.Slot(Some(SourceDiagnosticWorkerResult.slotOfRes result))))=Some last)in Run.
 assert(Owned:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records start)owner key)by(rewrite Records;exact Held).
 destruct(SourcePromiseClaimedResolverTicks.drive mode fuel pins ds hash parts base gate jobs owner key 5 start result _ last Owned Active At Run)
 as[visits[finished[Drive[Final[Same Found]]]]].
 set(after:=SourcePromiseFineSchedulerExecution.working finished owner(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body finished))(SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result))).
 assert(Resume:SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs finished after).
 { apply SourcePromiseClaimedScheduler.worker;split.
   - rewrite Final;eapply SourcePromiseFinePhase.resolved;[exact Found|exact Done].
   - unfold SourcePromiseClaimedPhase.Allowed;rewrite Final;rewrite Same;exact Owned. }
 destruct(SourcePromiseClaimedResolverTicks.append mode fuel pins ds hash parts base gate jobs start visits finished Drive
  [finished;after]after(SourcePromiseClaimedScheduler.more mode fuel pins ds hash parts base gate jobs finished after [after]after Resume
   (SourcePromiseClaimedScheduler.done mode fuel pins ds hash parts base gate jobs after)))as[tail Trace].
 exists(computed::tail),after,last;split;[eapply SourcePromiseClaimedScheduler.more;[exact Invoke|exact Trace]|].
 split.
 - change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers finished)owner(SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result))owner=
    SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result)).
   unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity.
 - split;[exact Found|split;[exact Stored|split;[exact Unlocked|exact Done]]].
Qed.
End Program.
End SourcePromiseClaimedResolverFinish.
