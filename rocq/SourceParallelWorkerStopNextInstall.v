(** Extend the direct claim to an entire mark-free installation at
    the selected index. The resolver writes its promise and GoodB runs
    with that newly readable slot. The publication and queue operations
    leave all higher records ready for subsequent direct claims. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelWorkerStopNextClaim SourceParallelWorkerStopPublish
 SourceParallelWorkerStopAcquired SourceParallelRefinedNotificationTransport
 SourceParallelWorkerStopCleanup SourceParallelInstallBody
 SourceParallelCallerMachine SourceParallelWorkerClaimMachine
 SourceParallelRuntimeControlledAcquire SourcePromiseAcquirePrelude
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseRecordCall SourcePromiseLookupAvailable SourcePromiseCheckingProgress
 SourcePromiseCallerChecking SourcePromiseCallerPromiseHistory SourcePromiseClaimAcquired
 SourcePromiseResolverControlComplete SourcePromiseResolverFootprint
 SourcePromiseGoodBProgress SourcePromiseCallerGoodB SourcePromiseInstallerResources
 SourcePromiseInstallerRetainedResources SourcePromiseInstallerControlled
 SourcePromiseInstallerControlledHistory SourcePromiseCallerControlledDefer
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceDiagnosticInstallPacket SourceDiagnosticWorkerResult.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopNextInstall.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation records := SourceParallelWorkerStopNextClaim.records.
Local Notation ref := (SourceInstallPublicationControl.reference Body.Packet).
Local Notation phase := SourceParallelWorkerStopAcquired.phase.
Local Notation idle := SourcePromiseFinePhase.Idle.
Local Notation ready := (SourcePromiseInstallerResources.Ready 0).
Local Notation retained := (SourcePromiseInstallerRetainedResources.Ready 0).
Local Notation caller := (C.caller W.Value).
Local Notation scheduled := (C.scheduled W.Value).
Local Notation selected := SourcePromiseAcquirePrelude.SelfInstall.

Definition readable index s := SourcePromiseLookupAvailable.Before index
 (Body.promises (Fine.body (PS.shared s))).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs key:nat).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation prefix := (history (PS.initial ds hash base gate jobs)).
Local Notation prepared := (SourceParallelWorkerStopNextClaim.Prepared mode fuel pins ds
 hash parts base gate jobs).
Local Notation other := (SourceParallelWorkerStopNextClaim.OtherRecords key).
Local Notation nextKey := (Datatypes.S key).
Local Notation taken := (SourceParallelWorkerStopAcquired.taken mode fuel pins ds hash parts
 base gate jobs).
Local Notation install := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash
 parts base gate jobs 0 key).
Local Notation defer := (SourcePromiseCallerControlledDefer.Call ds hash base gate jobs 0).
Local Notation acquire := (SourceParallelRuntimeControlledAcquire.Call W.Value mode fuel
 pins ds hash parts base gate jobs 0 key).

(** Retain both the promise prefix and the untouched physical records.
    Neither is a premise on the result of the installer. *)
Theorem installed origin claimed :
 0<parts -> key<length ds -> prefix origin -> taken origin claimed key ->
 phase claimed=idle -> readable key claimed -> ready claimed ->
 exists after packet next cell,
 install claimed after packet next /\
 prefix after /\ PS.pending after 0=None /\ retained next after /\
 nth_error (records after) key=Some cell /\
 P.cell (ref cell)=Some (SourceInstallRecordState.Done Body.Packet packet) /\
 readable nextKey after /\ other claimed after.
Proof.
 intros Positive Inside Prefix Take Idle Earlier Resources.
 destruct (nth_error ds key) as [d|] eqn:At; [|apply nth_error_Some in Inside;contradiction].
 destruct (SourcePromiseCheckingProgress.complete mode fuel pins ds hash parts base gate
   jobs 0 key claimed d Positive At Idle Earlier)
   as (computed & result & Query & Phase & QueryBody & Pending).
 destruct (SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs
   0 key origin claimed computed Prefix Take Query) as [Computed _].
 assert (ComputedResources : ready computed).
 { eapply SourcePromiseResolverFootprint.resources; [|exact Resources].
   unfold SourcePromiseResolverFootprint.Frame. rewrite QueryBody.
   split; [reflexivity|split;reflexivity]. }
 assert (ComputedEarlier : readable key computed).
 { unfold readable. rewrite QueryBody. exact Earlier. }
 destruct (SourcePromiseResolverControlComplete.completed mode fuel pins ds hash parts
   base gate jobs 0 key origin claimed computed result Prefix Take Query Phase)
   as (resolved & own & Resolver & Resolved & ResolveRun & ResolveFree & GoodB & OwnAt &
       Stored & Unlocked & Returned & Available & ResolverFrame).
 pose proof (SourcePromiseResolverFootprint.resources 0 computed resolved ResolverFrame
   ComputedResources) as ResolvedResources.
 pose proof (SourcePromiseCallerPromiseHistory.own mode fuel pins ds hash parts base gate
   jobs computed resolved key own (SourceDiagnosticWorkerResult.slotOfRes result) Computed
   ResolveRun ComputedEarlier OwnAt Stored) as AllReady.
 destruct (SourcePromiseGoodBProgress.complete mode fuel pins ds hash parts base gate jobs
   0 key result resolved Positive Resolved GoodB AllReady)
   as (checked & good & Check & GoodRun & Checked & Ready & CheckedBody & CheckedPending &
       Meaning).
 assert (CheckedFree : PS.pending checked 0=None) by (rewrite CheckedPending;exact ResolveFree).
 assert (CheckedResources : ready checked).
 { eapply SourcePromiseResolverFootprint.resources; [|exact ResolvedResources].
   unfold SourcePromiseResolverFootprint.Frame. rewrite CheckedBody.
   split; [reflexivity|split;reflexivity]. }
 assert (Same : records checked=records claimed).
 { unfold SourceParallelWorkerStopNextClaim.records,Fine.records.
   rewrite CheckedBody,(proj1 ResolverFrame),QueryBody. reflexivity. }
 set (packet:=SourceDiagnosticInstallPacket.make key result good).
 destruct (SourceParallelWorkerStopPublish.released mode fuel pins ds hash parts base gate
   jobs key packet checked Checked CheckedFree Ready CheckedResources)
   as (after & next & cell & Release & Run & Final & Free & Retained & AtRecord & Value & Keep).
 exists after,packet,next,cell. split.
 - exists computed,resolved,checked,result,good.
   split; [reflexivity|split; [exact Query|split; [exact Phase|]]].
   split; [exact Resolver|exact (conj Check Release)].
 - split; [exact Final|split; [exact Free|split; [exact Retained|]]].
   split; [exact AtRecord|split; [exact Value|split]].
   + eapply SourcePromiseCallerPromiseHistory.available; [exact Checked|exact Run|].
     rewrite CheckedBody. exact AllReady.
   + intros i Ne. rewrite (Keep i Ne),Same. reflexivity.
Qed.

(** The returned continuation still belongs to the installer until
    deferRecord consumes it. The final state can start the next claim. *)
Theorem next_install before :
 0<parts -> key<length ds -> prepared key (caller before) ->
 exists claimed stored deferred packet next cell,
 acquire before (scheduled before claimed) selected /\
 install claimed stored packet next /\ defer stored deferred next /\
 nth_error (records deferred) key=Some cell /\
 P.cell (ref cell)=Some (SourceInstallRecordState.Done Body.Packet packet) /\
 other (caller before) deferred /\ prepared nextKey deferred.
Proof.
 intros Positive Inside Prepared.
 destruct (SourceParallelWorkerStopNextClaim.next_claim mode fuel pins ds hash parts base
   gate jobs key before Inside Prepared)
   as (origin & claimed & Acquire & Prefix & Take & Claimed & Pending & Idle & Resources &
       Earlier & OtherClaim & Fresh).
 destruct (installed origin claimed Positive Inside Prefix Take Idle Earlier Resources)
   as (stored & packet & next & cell & Install & Stored & Free & Retained & At & Value &
       Readable & Kept).
 pose proof (SourceParallelWorkerStopAcquired.installed_idle mode fuel pins ds hash parts
   base gate jobs key origin claimed stored packet next Prefix Take Install) as StoredIdle.
 destruct (SourcePromiseCallerControlledDefer.complete mode fuel pins ds hash parts base
   gate jobs 0 stored next Stored Free Retained)
   as (deferred & Run & Defer & Clear & Released & Returned & Promises & Workers).
 pose proof (SourceParallelWorkerStopPublish.deferred ds hash base gate jobs stored deferred
   next Defer) as Same.
 assert (Others : other (caller before) deferred).
 { eapply SourceParallelWorkerStopNextClaim.other_append; [exact OtherClaim|].
   intros i Ne. rewrite Same. exact (Kept i Ne). }
 exists claimed,stored,deferred,packet,next,cell.
 split; [exact Acquire|split; [exact Install|split; [exact Defer|]]].
 split; [rewrite Same;exact At|split; [exact Value|split; [exact Others|]]].
 split.
 - eapply SourcePromiseClaimAcquired.append; [exact Stored|exact Run].
 - split; [exact Clear|split].
   + unfold SourceParallelWorkerStopAcquired.phase. rewrite Workers. exact StoredIdle.
   + split; [exact Released|split].
     * rewrite Promises. exact Readable.
     * intros i Higher Bound. rewrite Same,Kept by lia. exact (Fresh i Higher Bound).
Qed.
End Program.
End SourceParallelWorkerStopNextInstall.
Print Assumptions SourceParallelWorkerStopNextInstall.installed.
Print Assumptions SourceParallelWorkerStopNextInstall.next_install.
