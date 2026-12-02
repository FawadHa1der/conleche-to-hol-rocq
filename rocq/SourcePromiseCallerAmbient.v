(** Lift physical scheduler instructions into the same caller machine.
    Every intermediate scheduler step must retain the record array; this
    is the property to establish for the actual release program. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerRecordTrace SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseCallerAmbient.
Definition scheduled s out:=SourcePromiseCallerScheduler.state(SourcePromiseFineSchedulerExecution.scheduled(SourcePromiseCallerScheduler.shared s)out)(SourcePromiseCallerScheduler.pending s).
Lemma same s:scheduled s(SourcePromiseCallerPhysical.scheduler s)=s.
Proof. destruct s as[shared pending];destruct shared as[body workers];destruct body;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem one before after:SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs before after->
 SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet after=SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet before->
 forall s,SourcePromiseCallerPhysical.scheduler s=before->SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs s(scheduled s after).
Proof.
 intros Actual Frame s Reference.
 assert(Records:SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet after=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s)).
 { change(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet after=SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler s));rewrite Reference;exact Frame. }
 apply SourcePromiseCallerScheduler.unchanged.
 - apply SourcePromiseClaimedScheduler.ambient;[change(SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler s)after);rewrite Reference;exact Actual|exact Records].
 - exact Records.
Qed.
Theorem history before after:SourceSchedulerRecordTrace.Ambient SourceParallelInstallBody.Packet hash base gate ds jobs before after->
 forall s,SourcePromiseCallerPhysical.scheduler s=before->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs s(scheduled s after).
Proof.
 intro Run;induction Run as[before|before mid after First Frame Rest IH];intros s Reference.
 - rewrite<-Reference,same;constructor.
 - eapply SourcePromiseCallerScheduler.more;[eapply one;[exact First|exact Frame|exact Reference]|].
   exact(IH(scheduled s mid)eq_refl).
Qed.
End Program.
End SourcePromiseCallerAmbient.
