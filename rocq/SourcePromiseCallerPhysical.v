From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceParallelWorkerInitial SourceSchedulerQueueActorAmbientExecution.
Unset Implicit Arguments.
Module SourcePromiseCallerPhysical.
(** Physical scheduler validity follows from the same actual caller trace. *)
Definition scheduler s:=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Valid s:=SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(scheduler s).
Lemma shared before after:SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs before after->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body before))->SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body after)).
Proof.
 intro Run;destruct Run;intro Before;try exact Before; eapply SourceSchedulerQueueActorAmbientExecution.one;eassumption.
Qed.
Theorem step before after:SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof.
 intros Run Before;destruct(SourcePromiseCallerScheduler.projected mode fuel pins ds hash parts base gate jobs before after Run)as[Equal|Actual].
 - unfold Valid,scheduler;rewrite Equal;exact Before.
 - eapply shared;[exact Actual|exact Before].
Qed.
Theorem history before after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply step;eassumption]. Qed.
Theorem initialized out:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)out->Valid out.
Proof.
 intro Run;eapply history;[exact Run|].
 exact(proj1(SourceParallelWorkerInitial.resources ds hash base gate jobs 0)).
Qed.
End Program.
End SourcePromiseCallerPhysical.
