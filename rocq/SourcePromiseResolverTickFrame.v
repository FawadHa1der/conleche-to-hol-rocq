(** Every actual resolver tick embeds in the common claimed scheduler.
    The finite drive chooses only the invoking actor's real tick and
    preserves its held record throughout the protocol. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourceParallelInstallBody
 SourcePromiseProtocol SourcePromiseAtomic SourcePromiseArrayHistory SourceDeferredPromiseLookup ExportRoundsSet.
Import ListNotations.
From ConLeche Require Import SourcePromiseResolverFootprint.
Unset Implicit Arguments.
Module SourcePromiseResolverTickFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem one before result original next event:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records before)owner key->SourcePromiseFineSchedulerExecution.workers before owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before))key=Some original->SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original=Some(next,event)->
 exists after,SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseFineSchedulerExecution.workers after owner=SourcePromiseFinePhase.Active key result /\ SourcePromiseFineSchedulerExecution.records after=SourcePromiseFineSchedulerExecution.records before /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body after))key=Some next /\ SourcePromiseResolverFootprint.Frame before after.
Proof.
 intros Held Phase At Tick.
 exists(SourcePromiseFineSchedulerExecution.working before owner(ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before))key next)(SourcePromiseFinePhase.Active key result));split.
 - apply SourcePromiseClaimedScheduler.worker;split.
   + rewrite Phase;eapply SourcePromiseFinePhase.tick;[exact At|exact Tick].
   + unfold SourcePromiseClaimedPhase.Allowed;rewrite Phase;exact Held.
 - split.
   + change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers before)owner(SourcePromiseFinePhase.Active key result)owner=SourcePromiseFinePhase.Active key result).
     unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity.
   + split;[reflexivity|split;[eapply SourcePromiseArrayHistory.same;exact At|apply SourcePromiseResolverFootprint.working]].
Qed.
End Program.
End SourcePromiseResolverTickFrame.
