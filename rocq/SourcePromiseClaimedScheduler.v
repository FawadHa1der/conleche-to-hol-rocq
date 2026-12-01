(** The fine scheduler restricted by the source record-claim guard.
    All primitive effects embed into the checked scheduler. Unclaimed
    records keep their original unresolved promise throughout this
    pre-cleanup execution, including arbitrary record-call interleaving. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimedPhase SourcePromiseClaimInvariant
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin SourceTypedRefHistory SourceTypedRefProtocol
 SourceSchedulerMutex SourceInstallPublicationControl SourceInstallPublicationArray SourceDeferredPromiseLookup
 SourcePromiseProtocol SourceDependencyGraph SourceInstallPublicationArrayValid SourceInstallClaimFresh ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseClaimedScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module C:=SourcePromiseClaimedPhase.
Module R:=SourcePromiseFineRecordAction.
Module B:=SourceParallelInstallBody.
Definition Holds s:=SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot B.Packet
 (B.promises(S.body s))(S.records s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:S.State->S.State->Prop:=
 |worker:forall s owner out phase,
   C.Step mode fuel pins ds hash parts(S.records s)owner(B.promises(S.body s))(S.workers s owner)out phase->
   Step s(S.working s owner out phase)
 |record:forall s key cell action next event scheduler,
   nth_error(S.records s)key=Some cell->R.Allowed(S.workers s)key action->R.run action cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records s)key next->
   Step s(S.recorded s action scheduler)
 |ambient:forall s scheduler,
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=S.records s->Step s(S.scheduled s scheduler)
 |wait_cell:forall s out event,SourceTypedRefHistory.Step nat unit(B.waiting(S.body s))event out->Step s(S.waiting s out)
 |commit_mutex:forall s out,SourceSchedulerMutex.Step(B.mutex(S.body s))out->Step s(S.locked s out).
Theorem actual before after:Step before after->S.Step mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Run;destruct Run.
 - apply S.worker;exact(proj1 H).
 - eapply S.record;eassumption.
 - apply S.ambient;assumption.
 - eapply S.wait_cell;exact H.
 - apply S.commit_mutex;exact H.
Qed.
Theorem preserved before after:Step before after->Holds before->Holds after.
Proof.
 intro Run;destruct Run as[s owner out phase Actual|s key cell action next event scheduler At Allowed Call Actual Records|
 s scheduler Actual Records|s out event Actual|s out Actual];intro Before.
 - exact(C.preserved mode fuel pins ds hash parts(S.records s)owner _ _ _ _ Actual Before).
 - unfold Holds,S.records;cbn[S.recorded S.body B.promises B.scheduler];rewrite Records.
   eapply SourcePromiseClaimInvariant.record_history;[exact Before|].
   eapply SourceInstallPublicationArray.more.
   + eapply SourceInstallPublicationArray.indexed;[exact At|eapply R.actual;exact Call].
   + constructor.
 - unfold Holds,S.records;cbn[S.scheduled S.body B.promises B.scheduler];rewrite Records;exact Before.
 - exact Before.
 - exact Before.
Qed.
Inductive Trace:S.State->list S.State->S.State->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
Theorem history before visits after:Trace before visits after->
 S.Trace mode fuel pins ds hash parts base gate jobs before visits after /\ (Holds before->Holds after).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest[Shared Invariant]].
 - split;[constructor|intro Before;exact Before].
 - split;[eapply S.more;[apply actual;exact First|exact Shared]|intro Before;apply Invariant;eapply preserved;eassumption].
Qed.
Theorem initialized:Holds(S.initial ds hash base gate jobs).
Proof.
 change(SourcePromiseClaimInvariant.Holds SourceDeferredPromiseLookup.Slot B.Packet
  (repeat(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)(length ds))
  (SourceInstallPublicationArray.initial B.Packet(length(SourceDependencyGraph.run hash base gate ds jobs)))).
 rewrite SourceDependencyGraph.size;apply SourcePromiseClaimInvariant.initial.
Qed.
Theorem unclaimed visits out:Trace(S.initial ds hash base gate jobs)visits out->Holds out.
Proof. intro Run;apply(proj2(history _ _ _ Run));apply initialized. Qed.
Theorem valid_step before after:Step before after->
 Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records before)->
 Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records after).
Proof.
 intro Run;destruct Run as[s owner out phase Actual|s key cell action next event scheduler At Allowed Call Actual Records|
 s scheduler Actual Records|s out event Actual|s out Actual];intro Before;try exact Before.
 - change(Forall(SourceInstallPublicationControl.Valid B.Packet)(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)).
   rewrite Records;eapply SourceInstallPublicationArrayValid.one;[|exact Before].
   eapply SourceInstallPublicationArray.indexed;[exact At|eapply R.actual;exact Call].
 - change(Forall(SourceInstallPublicationControl.Valid B.Packet)(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)).
   rewrite Records;exact Before.
Qed.
Theorem valid_history before visits after:Trace before visits after->
 Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records before)->
 Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records after).
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply valid_step;eassumption]. Qed.
Theorem initial_records:Forall(SourceInstallPublicationControl.Valid B.Packet)(S.records(S.initial ds hash base gate jobs)).
Proof. apply SourceInstallPublicationArrayValid.initial. Qed.
Theorem fresh_claim visits before key cell owner old next out:
 Trace(S.initial ds hash base gate jobs)visits before->nth_error(S.records before)key=Some cell->
 SourceInstallPublicationControl.Step B.Packet cell(SourceTypedRefProtocol.Modify owner old true next)out->
 nth_error(B.promises(S.body before))key=Some(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot).
Proof.
 intros Run At Claim;apply(unclaimed visits before Run key cell At).
 eapply SourceInstallClaimFresh.origin;[|exact Claim].
 eapply SourceInstallPublicationArrayValid.lookup;[|exact At].
 eapply valid_history;[exact Run|apply initial_records].
Qed.
End Program.
End SourcePromiseClaimedScheduler.
