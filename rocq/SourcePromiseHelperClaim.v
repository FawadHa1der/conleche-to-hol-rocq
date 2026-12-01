(** An actual successful claim retains its original unresolved promise
    through its own nonresolving query steps and intervening execution by other claimed installers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseForeignScheduler SourcePromiseClaimedInterleave
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody SourcePromiseProtocol
 SourceTypedRefProtocol SourceInstallPublicationControl SourceInstallPublicationTicks SourceInstallPublicationArray
 SourceDeferredPromiseLookup SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseHelperClaim.
Module C:=SourcePromiseClaimedScheduler.
Module P:=SourcePromiseClaimedPhase.
Module F:=SourcePromiseForeignScheduler.
Module I:=SourcePromiseClaimedInterleave.
Module S:=SourcePromiseFineSchedulerExecution.
Module R:=SourcePromiseFineRecordAction.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem retained visits before key cell caller next old replacement scheduler later:
 C.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits before->
 nth_error(S.records before)key=Some cell->
 R.run(R.Tick caller)cell=Some(next,SourceTypedRefProtocol.Modify caller old true replacement)->
 SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body before))scheduler->
 SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
  ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records before)key next->
 I.Runs mode fuel pins ds hash parts base gate jobs caller(S.recorded before(R.Tick caller)scheduler)later->
 P.Owns(S.records later)caller key /\
 nth_error(B.promises(S.body later))key=Some(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot).
Proof.
 intros Run At Tick Physical Records Others.
 pose proof(R.actual(R.Tick caller)cell next(SourceTypedRefProtocol.Modify caller old true replacement)Tick)as Claim.
 pose proof(C.fresh_claim mode fuel pins ds hash parts base gate jobs visits before key cell caller old replacement next Run At Claim)as Fresh.
 assert(Step:C.Step mode fuel pins ds hash parts base gate jobs before(S.recorded before(R.Tick caller)scheduler)).
 { eapply C.record;[exact At|exact I|exact Tick|exact Physical|exact Records]. }
 assert(Valid:F.Valid(S.recorded before(R.Tick caller)scheduler)).
 { eapply C.valid_step;[exact Step|].
   eapply C.valid_history;[exact Run|apply C.initial_records]. }
 assert(Held:P.Owns(S.records(S.recorded before(R.Tick caller)scheduler))caller key).
 { exists next;split.
   - change(nth_error(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)key=Some next).
     rewrite Records;eapply SourceInstallPublicationArray.same;exact At.
   - eapply SourceInstallPublicationTicks.claimed;exact Claim. }
 destruct(I.history mode fuel pins ds hash parts base gate jobs caller key _ _ Others Valid Held)
 as[After[Owned Same]].
 split;[exact Owned|rewrite Same;exact Fresh].
Qed.
End Program.
End SourcePromiseHelperClaim.
