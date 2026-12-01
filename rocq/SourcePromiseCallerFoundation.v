(** Packets returned by the literal acquisition branches or by a
    returning waitDone iteration feed commit and the constructed
    foundation. Their values follow from actual worker histories;
    no supplied equality with the source checker result is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend HoleAcc NatWfChecks
 CoreKnot SourceIndex CachedInstallDriver SourcePromisePacketFoundation SourcePromisePacketReceipt
 SourcePromiseAcquireReceipt SourcePromiseWaitReceipt SourcePromiseCommitAcquire SourceParallelWaitIteration
 SourcePromiseWorkerHistory SourceParallelInstallBody SourcePromiseArrayHistory SourceDeferredPromiseLookup
 SourceInstallPublicationArray SourceSchedulerQueueActorPacketOrigin SourcePublishedCommit
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourcePoolMonitoredResults SourceCapableFoundation SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePromiseCallerFoundation.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive Returned final key packet:Prop:=
 |acquired:forall selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter n events,
 SourcePromiseCommitAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1 out liveAfter selfAfter countersAfter(SourcePromiseCommitAcquire.Available packet)->
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->Returned final key packet
 |waited:forall who s countersBefore t0 t1 out countersAfter n events,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter
 (SourceParallelWaitIteration.Returned packet)->
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records Packet(SourceParallelInstallBody.scheduler out))->Returned final key packet.
Theorem receipt final key packet:Returned final key packet->
 SourcePromisePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 intro Actual;destruct Actual.
 - eapply SourcePromiseAcquireReceipt.received;eassumption.
 - eapply SourcePromiseWaitReceipt.received;eassumption.
Qed.
Definition Delivered final(packets:list(option Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Returned final key packet.
Theorem receipts final packets:Delivered final packets->
 SourcePromisePacketReceipt.Delivered mode fuel pins ds hash parts base gate jobs final packets.
Proof.
 intros Calls key Inside;destruct(Calls key Inside)as[packet[At Actual]].
 exists packet;split;[exact At|apply receipt;exact Actual].
Qed.
End Program.
Local Opaque SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
 (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem accepted ds hash parts base gate installJobs final packets installed jobs stride t0 choices trace rep:
 0<parts->Delivered mode CoreKnot.checkFuel pins ds hash parts base gate installJobs final packets->
 SourceDiagnosticPacketCommit.run mode CoreKnot.checkFuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(CachedInstallDriver.environment installed)(CachedInstallDriver.pendingChecks installed)
 jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 let env:=SourceIndex.environment(CachedInstallDriver.environment installed)in
 (exists model:EnvModel env,inhabited(SourceCapableFoundation.State C M H env model)) /\
 (forall ci,In ci(env_consts env)->cv_type(toConstantVal ci)=EConst falseName[]->False).
Proof.
 intros Parts Calls Installed Checked.
 exact(SourcePromisePacketFoundation.accepted C M H mode pins verified OccChoice TupleExt TreeMeta
 ds hash parts base gate installJobs final packets installed jobs stride t0 choices trace rep Parts
 (receipts mode CoreKnot.checkFuel pins ds hash parts base gate installJobs final packets Calls)Installed Checked).
Qed.
End Foundation.
End SourcePromiseCallerFoundation.
