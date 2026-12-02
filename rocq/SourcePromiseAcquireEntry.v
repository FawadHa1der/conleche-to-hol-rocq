(** The literal acquisition prefix transfers installer entry resources.
    Its actual read and conditional claim retain the selected worker phase
    and earlier resolved slots. A true branch derives its held claim from
    the initialized record history, without a supplied ownership certificate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseAcquirePrelude SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourcePromiseRecordCallerState SourcePromiseFineSchedulerExecution SourcePromisePublishFootprint SourceParallelInstallBody
 SourcePromiseInstallerResources SourcePromiseLookupAvailable SourcePromiseClaimAcquired SourcePromiseClaimedPhase SourcePromiseFinePhase.
Unset Implicit Arguments.
Module SourcePromiseAcquireEntry.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem phase before after result:
 SourcePromiseAcquirePrelude.History mode fuel pins ds hash parts base gate jobs owner key before(SourcePromiseAcquirePrelude.state after(SourcePromiseAcquirePrelude.Done result))->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner.
Proof.
 destruct result;cbn[SourcePromiseAcquirePrelude.History SourcePromiseAcquirePrelude.control SourcePromiseAcquirePrelude.machine];intro History.
 - exact(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ History).
 - destruct History as[observed[Read Take]].
   pose proof(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ Take)as TakePhase.
   pose proof(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ Read)as ReadPhase.
   cbn[SourcePromiseRecordCall.machine]in TakePhase,ReadPhase;rewrite TakePhase;exact ReadPhase.
 - destruct History as[observed[Read Take]].
   pose proof(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ Take)as TakePhase.
   pose proof(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ Read)as ReadPhase.
   cbn[SourcePromiseRecordCall.machine]in TakePhase,ReadPhase;rewrite TakePhase;exact ReadPhase.
Qed.
Theorem held before after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseAcquirePrelude.History mode fuel pins ds hash parts base gate jobs owner key before(SourcePromiseAcquirePrelude.state after(SourcePromiseAcquirePrelude.Done SourcePromiseAcquirePrelude.SelfInstall))->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))owner key.
Proof.
 intros Prefix[observed[Read Take]].
 eapply SourcePromiseClaimAcquired.acquired;[eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Read)]|exact Take].
Qed.
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Idle->SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->SourcePromiseInstallerResources.Ready owner before->exists after result,
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseAcquirePrelude.state before(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(SourcePromiseAcquirePrelude.state after(SourcePromiseAcquirePrelude.Done result)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\ SourcePromiseCallerScheduler.pending after owner=None /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle /\ SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))) /\ SourcePromiseInstallerResources.Ready owner after /\
 SourcePromisePublishFootprint.Frame before after /\ SourcePromiseAcquirePrelude.History mode fuel pins ds hash parts base gate jobs owner key before(SourcePromiseAcquirePrelude.state after(SourcePromiseAcquirePrelude.Done result)).
Proof.
 intros Prefix Free Idle Earlier Resources.
 destruct(SourcePromiseAcquirePrelude.complete mode fuel pins ds hash parts base gate jobs owner key before Prefix Free)as(after & result & Run & Initialized & Available & Frame & History).
 exists after,result;split;[exact Run|split;[exact Initialized|split;[exact Available|split]]].
 - rewrite(phase before after result History);exact Idle.
 - split.
   + rewrite(proj1(proj2 Frame));exact Earlier.
   + split;[eapply SourcePromiseInstallerResources.publication;[exact Frame|exact Resources]|split;assumption].
Qed.
End Program.
End SourcePromiseAcquireEntry.
