(** Literal resolver invocation, all five promise ticks and the actual
    return are retained in one selected-owner control trace. Reachability,
    caller availability and the resolved cell are consequences of that
    execution from a successful claim, not instruction premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseCallerChecking
 SourcePromiseResolverControl SourcePromiseResolverControlEntry SourcePromiseResolverControlTicks SourcePromiseTakeResumed SourcePromiseClaimAcquired
 SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution
 SourcePromiseFinePhase SourceParallelInstallBody SourcePromiseProtocol SourcePromiseAtomic SourceDeferredPromiseLookup
 SourceDiagnosticWorkerResult SourceSchedulerQueueActorRecordReady.
From ConLeche Require Import SourcePromiseResolverFootprint.
Unset Implicit Arguments.
Module SourcePromiseResolverControlComplete.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Lemma append result before mid after:
 SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result before mid ->
 SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result mid after ->
 SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result before after.
Proof.
 intro Run;induction Run as[s|s middle out First Rest IH];intro Tail.
 - exact Tail.
 - eapply SourcePromiseResolverControl.more;[exact First|apply IH;exact Tail].
Qed.
Theorem completed before claimed computed result:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key claimed computed->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared computed)owner=SourcePromiseFinePhase.Resolve key result->
 exists after cell,SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result computed after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs computed after /\ SourcePromiseCallerScheduler.pending after owner=None /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result) /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key=Some cell /\
 SourcePromiseProtocol.stored SourceDeferredPromiseLookup.Slot cell=Some(Some(SourceDiagnosticWorkerResult.slotOfRes result)) /\
 SourcePromiseProtocol.mutex SourceDeferredPromiseLookup.Slot cell=None /\
 SourcePromiseProtocol.threads SourceDeferredPromiseLookup.Slot cell owner=SourcePromiseProtocol.Done SourceDeferredPromiseLookup.Slot /\
 SourceSchedulerQueueActorRecordReady.ArrayReady SourceParallelInstallBody.Packet owner(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)) /\ SourcePromiseResolverFootprint.Frame(SourcePromiseCallerScheduler.shared computed)(SourcePromiseCallerScheduler.shared after).
Proof.
 intros Prefix Call Query Phase.
 destruct(SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs owner key before claimed computed Prefix Call Query)
 as[Initialized[Interleave[Held Fresh]]].
 destruct(SourcePromiseResolverControlEntry.invoked mode fuel pins ds hash parts base gate jobs owner key before claimed computed result Prefix Call Interleave Phase)
 as[start[Invoked[Active[Records[At Frame1]]]]].
 assert(Owned:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared start))owner key)by(rewrite Records;exact Held).
 destruct(SourcePromiseAtomic.completes SourceDeferredPromiseLookup.Slot owner
  (Some(SourceDiagnosticWorkerResult.slotOfRes result))(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)
  eq_refl(or_introl eq_refl))as[last[Run[Stored[Unlocked Done]]]].
 change(SourcePromiseAtomic.drive SourceDeferredPromiseLookup.Slot 5 owner
  (SourcePromiseProtocol.update SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)owner
   (SourcePromiseProtocol.Fast SourceDeferredPromiseLookup.Slot(Some(SourceDiagnosticWorkerResult.slotOfRes result))))=Some last)in Run.
 destruct(SourcePromiseResolverControlTicks.drive mode fuel pins ds hash parts owner key 5 start result _ last Owned Active At Run)
 as[finished[Drive[Final[Same[Found Frame2]]]]].
 set(after:=SourcePromiseResolverControl.working owner finished
  (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared finished)))
  (SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result))).
 assert(Resume:SourcePromiseResolverControl.Step mode fuel pins ds hash parts owner key result finished after).
 { apply SourcePromiseResolverControl.advance;[right;exact Final|].
   rewrite Final;eapply SourcePromiseFinePhase.resolved;[exact Found|exact Done]. }
 assert(Controlled:SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result computed after).
 { eapply SourcePromiseResolverControl.more;[exact Invoked|eapply append;[exact Drive|eapply SourcePromiseResolverControl.more;[exact Resume|constructor]]]. }
 assert(Actual:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs computed after).
 { eapply SourcePromiseResolverControl.actual;[exact Controlled|exact Held]. }
 assert(Reachable:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after).
 { eapply SourcePromiseClaimAcquired.append;[exact Initialized|exact Actual]. }
 assert(Free:SourcePromiseCallerScheduler.pending after owner=None).
 { rewrite(SourcePromiseResolverControl.pending mode fuel pins ds hash parts owner key result computed after Controlled).
   rewrite(SourcePromiseCallerChecking.pending mode fuel pins ds hash parts base gate jobs owner key claimed computed Query).
   exact(SourcePromiseTakeResumed.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Call). }
 exists after,last;split;[exact Controlled|split;[exact Reachable|split;[exact Actual|split;[exact Free|split]]]].
 - change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared finished))owner(SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result))owner=
    SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result)).
   unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity.
 - split;[exact Found|split;[exact Stored|split;[exact Unlocked|split;[exact Done|]]]].
   split;[eapply SourcePromiseCallerScheduler.available;[exact Reachable|exact Free]|].
   eapply SourcePromiseResolverFootprint.append;[exact Frame1|].
   eapply SourcePromiseResolverFootprint.append;[exact Frame2|apply SourcePromiseResolverFootprint.working].
Qed.
End Program.
End SourcePromiseResolverControlComplete.

Print Assumptions SourcePromiseResolverControlComplete.completed.
