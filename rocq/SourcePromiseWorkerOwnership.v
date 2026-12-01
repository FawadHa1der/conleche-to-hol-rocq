(** Every live worker phase in initialized claimed execution retains
    its actual installation ticket. Publication resets only its own worker
    to idle, so no downstream ownership premise is needed for goodB/Ready. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseFinePhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFineRecordAction
 SourcePromiseRecordOwnership SourcePromiseCallerScheduler SourceParallelInstallBody SourceInstallPublicationControl
 SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseWorkerOwnership.
Definition key phase:=match phase with
 |SourcePromiseFinePhase.Idle=>None|SourcePromiseFinePhase.Checking k _|SourcePromiseFinePhase.Resolve k _|SourcePromiseFinePhase.Active k _|SourcePromiseFinePhase.GoodB k _ _|SourcePromiseFinePhase.Ready k _=>Some k end.
Definition Holds s:=forall owner index,key(SourcePromiseFineSchedulerExecution.workers s owner)=Some index->SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records s)owner index.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma local records owner states before out after:
 SourcePromiseClaimedPhase.Step mode fuel pins ds hash parts records owner states before out after->
 (forall index,key before=Some index->SourcePromiseClaimedPhase.Owns records owner index)->
 forall index,key after=Some index->SourcePromiseClaimedPhase.Owns records owner index.
Proof.
 intros[Actual Guard]Before index At;destruct Actual;cbn[key]in At;injection At as Equal;subst index.
 all:first[exact Guard|apply Before;reflexivity].
Qed.
Lemma worker s owner out phase:Holds s->
 SourcePromiseClaimedPhase.Step mode fuel pins ds hash parts(SourcePromiseFineSchedulerExecution.records s)owner(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body s))(SourcePromiseFineSchedulerExecution.workers s owner)out phase->
 Holds(SourcePromiseFineSchedulerExecution.working s owner out phase).
Proof.
 intros Before Actual observer index At.
 change(key(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers s)owner phase observer)=Some index)in At.
 unfold SourcePromiseFineGlobalExecution.replace in At;destruct(observer=?owner)eqn:Same.
 - apply Nat.eqb_eq in Same;subst observer;eapply local;[exact Actual|apply Before|exact At].
 - apply Before;exact At.
Qed.
Lemma after action workers observer index:key(SourcePromiseFineRecordAction.after workers action observer)=Some index->
 key(workers observer)=Some index /\ SourcePromiseRecordOwnership.Retains observer action.
Proof.
 destruct action;intro At;try(split;[exact At|exact I]).
 change(key(if observer=?owner then SourcePromiseFinePhase.Idle else workers observer)=Some index)in At.
 destruct(observer=?owner)eqn:Same;[discriminate|].
 split;[exact At|apply Nat.eqb_neq;exact Same].
Qed.
Theorem step before afterState:SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs before afterState->
 Forall(SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records before)->Holds before->Holds afterState.
Proof.
 intro Run;destruct Run as[s owner out phase Actual|s index cell action next event scheduler At Allowed Call Physical Records|
 s scheduler Physical Records|s out event Physical|s out Physical];intros Valid Before.
 - eapply worker;[exact Before|exact Actual].
 - intros observer index0 Active.
   change(key(SourcePromiseFineRecordAction.after(SourcePromiseFineSchedulerExecution.workers s)action observer)=Some index0)in Active.
   destruct(after action(SourcePromiseFineSchedulerExecution.workers s)observer index0 Active)as[Prior Retains].
   change(SourcePromiseClaimedPhase.Owns(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)observer index0);rewrite Records.
   eapply SourcePromiseRecordOwnership.indexed;[exact Valid|apply Before;exact Prior|exact Retains|exact At|exact Call].
 - intros observer index Active.
   change(SourcePromiseClaimedPhase.Owns(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)observer index);rewrite Records.
   apply Before;exact Active.
 - exact Before.
 - exact Before.
Qed.
Theorem history before visits afterState:SourcePromiseClaimedScheduler.Trace mode fuel pins ds hash parts base gate jobs before visits afterState->
 Forall(SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records before)->Holds before->Holds afterState.
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH];intros Valid Before.
 - exact Before.
 - apply IH;[eapply SourcePromiseClaimedScheduler.valid_step;[exact First|exact Valid]|eapply step;[exact First|exact Valid|exact Before]].
Qed.
Theorem initialized:Holds(SourcePromiseFineSchedulerExecution.initial ds hash base gate jobs).
Proof. intros owner index At;discriminate. Qed.
Theorem caller out:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)out->Holds(SourcePromiseCallerScheduler.shared out).
Proof.
 intro Run;destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Run)as[visits Trace].
 eapply history;[exact Trace|apply SourcePromiseClaimedScheduler.initial_records|apply initialized].
Qed.
End Program.
End SourcePromiseWorkerOwnership.
