(** The actual resolver protocol runs in the same caller state.
    Every tick retains the complete pending-call function, so later
    source record calls use the initialized caller discipline. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseResolverTickFrame
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseClaimedPhase SourceParallelInstallBody
 SourcePromiseProtocol SourcePromiseAtomic SourceDeferredPromiseLookup.
From ConLeche Require Import SourcePromiseResolverFootprint.
Unset Implicit Arguments.
Module SourcePromiseResolverDriveFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem drive steps before result original last:
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Active key result->
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))key=Some original->
 SourcePromiseAtomic.drive SourceDeferredPromiseLookup.Slot steps owner original=Some last->
 exists after,SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\ SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Active key result /\
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before) /\
 nth_error(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key=Some last /\ SourcePromiseResolverFootprint.Frame(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after).
Proof.
 revert before original;induction steps as[|steps IH];intros before original Held Phase At Drive;[discriminate|].
 cbn[SourcePromiseAtomic.drive]in Drive.
 destruct(SourcePromiseProtocol.tick SourceDeferredPromiseLookup.Slot owner original)as[[next event]|]eqn:Tick;[|discriminate].
 destruct(SourcePromiseResolverTickFrame.one mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseCallerScheduler.shared before)result original next event Held Phase At Tick)
 as[mid[Actual[Active[Records[Next Frame1]]]]].
 assert(Caller:SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before(SourcePromiseCallerScheduler.state mid(SourcePromiseCallerScheduler.pending before))).
 { apply SourcePromiseCallerScheduler.unchanged;[exact Actual|exact Records]. }
 destruct(SourcePromiseAtomic.done SourceDeferredPromiseLookup.Slot(SourcePromiseProtocol.threads SourceDeferredPromiseLookup.Slot next owner))eqn:Done.
 - injection Drive as Equal;subst last;exists(SourcePromiseCallerScheduler.state mid(SourcePromiseCallerScheduler.pending before));split.
   + eapply SourcePromiseCallerScheduler.more;[exact Caller|constructor].
   + split;[reflexivity|split;[exact Active|split;[exact Records|split;[exact Next|exact Frame1]]]].
 - assert(Owned:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records mid)owner key)by(rewrite Records;exact Held).
   destruct(IH(SourcePromiseCallerScheduler.state mid(SourcePromiseCallerScheduler.pending before))next Owned Active Next Drive)as[after[Run[Pending[After[Same[Final Frame2]]]]]].
   exists after;split;[eapply SourcePromiseCallerScheduler.more;[exact Caller|exact Run]|].
   split;[exact Pending|split;[exact After|split;[transitivity(SourcePromiseFineSchedulerExecution.records mid);assumption|split;[exact Final|eapply SourcePromiseResolverFootprint.append;eassumption]]]].
Qed.
End Program.
End SourcePromiseResolverDriveFrame.
