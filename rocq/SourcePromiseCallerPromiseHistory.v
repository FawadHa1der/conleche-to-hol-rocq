(** Promise history and slot availability follow from the same caller
    execution. Earlier actual replies survive interleavings; resolving the
    selected record extends availability by one without prescribing values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace
 SourcePromiseFineGlobalInvariant SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceDeferredPromiseReadStable
 SourcePromiseLookupAvailable SourceParallelInstallBody SourcePromiseProtocol SourcePromiseSlots.
Unset Implicit Arguments.
Module SourcePromiseCallerPromiseHistory.
Lemma observed states key cell value:nth_error states key=Some cell->
 SourcePromiseProtocol.stored SourceDeferredPromiseLookup.Slot cell=Some(Some value)->
 SourceDeferredPromiseLookup.slot states key=Some(Some value).
Proof. intros At Stored;unfold SourceDeferredPromiseLookup.slot;rewrite At;unfold SourcePromiseSlots.read;rewrite Stored;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem projected before after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))).
Proof.
 intro Run;destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Run)as[visits History].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ History))as Shared.
 destruct(SourcePromiseFineSchedulerTrace.projected mode fuel pins ds hash parts base gate jobs _ _ _ Shared)as[states[Global Members]].
 exact(SourcePromiseFineGlobalTrace.progress mode fuel pins ds hash parts _ _ _ Global).
Qed.
Theorem initialized after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))).
Proof.
 intro Prefix;apply(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot _ _ (projected _ _ Prefix)(SourcePromiseArrayHistory.initial SourceDeferredPromiseLookup.Slot(length ds)))).
Qed.
Theorem available before after bound:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->
 SourcePromiseLookupAvailable.Before bound(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 SourcePromiseLookupAvailable.Before bound(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))).
Proof.
 intros Prefix Run Ready key Inside;destruct(Ready key Inside)as[answer Reply];exists answer.
 eapply SourceDeferredPromiseReadStable.slot;[exact(projected _ _ Run)|exact(initialized _ Prefix)|exact Reply].
Qed.
Theorem own before after key cell value:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key=Some cell->
 SourcePromiseProtocol.stored SourceDeferredPromiseLookup.Slot cell=Some(Some value)->
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))).
Proof.
 intros Prefix Run Earlier At Stored index Bound.
 destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;exists(Some value);eapply observed;[exact At|exact Stored].
 - apply(available before after key Prefix Run Earlier index);lia.
Qed.
End Program.
End SourcePromiseCallerPromiseHistory.
