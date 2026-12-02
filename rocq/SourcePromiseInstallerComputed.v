(** Complete the marking-free install body after an actual successful
    claim: execute workerRes queries, resolve the real own promise, compute
    goodB from bounded actual slot reads, publish, handshake and release.
    Earlier slot availability and caller resource readiness are entry conditions
    for the enclosing commit/worker source PCs to establish; no result, fresh
    promise, release frame or completed checker trace is an input. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseClaimAcquired
 SourcePromiseTakeFreshReturned SourcePromiseClaimedScheduler SourcePromiseCallerChecking SourcePromiseCheckingProgress
 SourcePromiseCallerPromiseHistory SourcePromiseLookupAvailable SourcePromiseResolverFinishFrame SourcePromiseResolverFootprint
 SourcePromiseGoodBProgress SourcePromiseCallerGoodB SourcePromiseInstallerTail SourcePromiseInstallerResources
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourceParallelInstallBody SourcePromiseProtocol
 SourcePromiseForeignScheduler SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceDiagnosticInstallPacket
 SourceDiagnosticWorkerResult SourcePromiseFineHistory SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceSchedulerReadyRecords.
From ConLeche Require Import SourceSchedulerQueueActorState SourcePromiseCallerPhysical SourceDeferredCallerProgram SourcePromiseForeignFreshClaim.
Unset Implicit Arguments.
Module SourcePromiseInstallerComputed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Executed claimed after:=exists computed resolved checked result good,
 SourcePromiseCallerChecking.Runs mode fuel pins ds hash parts base gate jobs owner key claimed computed /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared computed)owner=SourcePromiseFinePhase.Resolve key result /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs computed resolved /\
 SourcePromiseCallerGoodB.Runs mode fuel pins ds hash parts base gate jobs owner key result resolved checked /\
 SourcePromiseInstallerTail.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceDiagnosticInstallPacket.make key result good)checked after.
Theorem complete before claimed:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared claimed)owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared claimed)))->SourcePromiseInstallerResources.Ready owner claimed->
 exists after packet continuation cell,Executed claimed after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs claimed after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromiseInstallerResources.Ready owner after /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 SourceSchedulerQueueActorState.SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.SourcePromiseCallerPhysical.scheduler after)owner=
 SourceSchedulerQueueActorState.SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.SourceDeferredCallerProgram.Return continuation).
Proof.
 intros Parts Prefix Claim Idle Earlier Resources.
 assert(Claimed:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)claimed).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Claim)]. }
 destruct(SourcePromiseTakeFreshReturned.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Prefix Claim)as[Held Fresh].
 pose proof(SourcePromiseCallerPromiseHistory.projected mode fuel pins ds hash parts base gate jobs _ _ Claimed)as PromiseHistory.
 destruct(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot _ _ PromiseHistory(SourcePromiseArrayHistory.initial SourceDeferredPromiseLookup.Slot(length ds)))as[Promises[Size Saved]].
 change(length(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared claimed)))=length(repeat(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)(length ds)))in Size;rewrite repeat_length in Size.
 assert(Inside:key<length ds).
 { rewrite<-Size;apply nth_error_Some;unfold SourcePromiseForeignFreshClaim.SourcePromiseForeignFreshClaim.Fresh in Fresh;rewrite Fresh;discriminate. }
 destruct(nth_error ds key)as[d|]eqn:At;[|apply nth_error_Some in Inside;contradiction].
 destruct(SourcePromiseCheckingProgress.complete mode fuel pins ds hash parts base gate jobs owner key claimed d Parts At Idle Earlier)
 as(computed & result & Query & Phase & Body & Pending).
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Claimed)as[visits ClaimHistory].
 assert(Records:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared claimed)).
 { eapply SourcePromiseClaimedScheduler.valid_history;[exact ClaimHistory|apply SourcePromiseClaimedScheduler.initial_records]. }
 destruct(SourcePromiseCallerChecking.projected mode fuel pins ds hash parts base gate jobs owner key claimed computed Query Records Held)as[QueryActual Interleave].
 assert(Computed:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)computed).
 { eapply SourcePromiseClaimAcquired.append;[exact Claimed|exact QueryActual]. }
 assert(ComputedResources:SourcePromiseInstallerResources.Ready owner computed).
 { eapply SourcePromiseResolverFootprint.resources;[unfold SourcePromiseResolverFootprint.Frame;rewrite Body;split;[reflexivity|split;reflexivity]|exact Resources]. }
 assert(ComputedEarlier:SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared computed))))by(rewrite Body;exact Earlier).
 destruct(SourcePromiseResolverFinishFrame.completed mode fuel pins ds hash parts base gate jobs owner key before claimed computed result Prefix Claim Query Phase)
 as(resolved & own & Resolved & ResolveRun & ResolveFree & GoodB & OwnAt & Stored & Unlocked & Returned & Available & ResolverFrame).
 assert(ResolvedResources:SourcePromiseInstallerResources.Ready owner resolved)by(eapply SourcePromiseResolverFootprint.resources;[exact ResolverFrame|exact ComputedResources]).
 pose proof(SourcePromiseCallerPromiseHistory.own mode fuel pins ds hash parts base gate jobs computed resolved key own(SourceDiagnosticWorkerResult.slotOfRes result)Computed ResolveRun ComputedEarlier OwnAt Stored)as AllReady.
 destruct(SourcePromiseGoodBProgress.complete mode fuel pins ds hash parts base gate jobs owner key result resolved Parts Resolved GoodB AllReady)
 as(checked & good & Check & GoodRun & Checked & Ready & CheckedBody & CheckedPending & Meaning).
 assert(CheckedFree:SourcePromiseCallerScheduler.pending checked owner=None)by(rewrite CheckedPending;exact ResolveFree).
 assert(CheckedResources:SourcePromiseInstallerResources.Ready owner checked).
 { eapply SourcePromiseResolverFootprint.resources;[unfold SourcePromiseResolverFootprint.Frame;rewrite CheckedBody;split;[reflexivity|split;reflexivity]|exact ResolvedResources]. }
 destruct(SourcePromiseInstallerTail.complete mode fuel pins ds hash parts base gate jobs owner key(SourceDiagnosticInstallPacket.make key result good)checked Parts Checked CheckedFree Ready CheckedResources)
 as(after & deps & replies & cell & Tail & TailRun & Final & OutFree & OutResources & Row & Keys & AtRecord & RecordValue & FinalMeaning & OutAt & Receipts).
 exists after,(SourceDiagnosticInstallPacket.make key result good),(hd_error(SourceSchedulerReadyRecords.ready replies)),cell;split.
 - exists computed,resolved,checked,result,good;split;[exact Query|split;[exact Phase|split;[exact ResolveRun|split;assumption]]].
 - split.
   + eapply SourcePromiseClaimAcquired.append;[exact QueryActual|].
     eapply SourcePromiseClaimAcquired.append;[exact ResolveRun|].
     eapply SourcePromiseClaimAcquired.append;[exact GoodRun|exact TailRun].
   + split;[exact Final|split;[exact OutFree|split;[exact OutResources|split;[exact FinalMeaning|split;[exact AtRecord|split;assumption]]]]].
Qed.
End Program.
End SourcePromiseInstallerComputed.
