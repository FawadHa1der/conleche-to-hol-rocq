(** Concrete resolver ticks keep the source call active until its actual
    promise thread has returned. This drive retains those exact steps,
    rather than forgetting them into an arbitrary caller trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseResolverControl SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase
 SourcePromiseClaimedPhase SourceParallelInstallBody SourcePromiseProtocol SourcePromiseAtomic
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourcePromiseResolverFootprint ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseResolverControlTicks.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts owner key:nat).
Theorem one before result original next event:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))key=Some original->
 SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original=Some(next,event)->
 exists after,SourcePromiseResolverControl.Step mode fuel pins ds hash parts owner key result before after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Active key result /\
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before) /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key=Some next /\
 SourcePromiseResolverFootprint.Frame(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after).
Proof.
 intros Held Phase At Tick.
 exists(SourcePromiseResolverControl.working owner before
 (ExportRoundsSet.set(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))key next)
 (SourcePromiseFinePhase.Active key result));split.
 - apply SourcePromiseResolverControl.advance;[right;exact Phase|].
   rewrite Phase;eapply SourcePromiseFinePhase.tick;[exact At|exact Tick].
 - split.
   + change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before))owner(SourcePromiseFinePhase.Active key result)owner=SourcePromiseFinePhase.Active key result).
     unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity.
   + split;[reflexivity|split;[eapply SourcePromiseArrayHistory.same;exact At|apply SourcePromiseResolverFootprint.working]].
Qed.
Theorem drive steps before result original last:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))key=Some original->
 SourcePromiseAtomic.drive SourceDeferredPromiseLookup.Slot steps owner original=Some last->
 exists after,SourcePromiseResolverControl.Runs mode fuel pins ds hash parts owner key result before after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Active key result /\
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before) /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key=Some last /\
 SourcePromiseResolverFootprint.Frame(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after).
Proof.
 revert before original;induction steps as[|steps IH];intros before original Held Phase At Drive;[discriminate|].
 cbn[SourcePromiseAtomic.drive]in Drive.
 destruct(SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original)as[[next event]|]eqn:Tick;[|discriminate].
 destruct(one before result original next event Held Phase At Tick)as(mid & Actual & Active & Records & Next & Frame1).
 destruct(SourcePromiseAtomic.done SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.threads SourceDeferredPromiseLookup.Slot next owner))eqn:Done.
 - injection Drive as Equal;subst last;exists mid;split.
   + eapply SourcePromiseResolverControl.more;[exact Actual|constructor].
   + split;[exact Active|split;[exact Records|split;[exact Next|exact Frame1]]].
 - assert(Owned:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared mid))owner key)by(rewrite Records;exact Held).
   destruct(IH mid next Owned Active Next Drive)as(after & Run & After & Same & Final & Frame2).
   exists after;split;[eapply SourcePromiseResolverControl.more;[exact Actual|exact Run]|].
   split;[exact After|split;[transitivity(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared mid));assumption|split;[exact Final|eapply SourcePromiseResolverFootprint.append;eassumption]]].
Qed.
End Program.
End SourcePromiseResolverControlTicks.
Print Assumptions SourcePromiseResolverControlTicks.drive.
