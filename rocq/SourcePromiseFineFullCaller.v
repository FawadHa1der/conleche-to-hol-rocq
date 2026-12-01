(** Full literal acquisition, including complete waitDone, obtains its
    receipt from the initialized shared execution's actual final view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineFullAcquire SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace
 SourcePromiseFineGlobalTrace SourcePromiseFinePacketReceipt SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseFineFullCaller.
Module S:=SourcePromiseFineSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Returned(visits:list S.State)key packet:=
 exists selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 endpoint liveAfter selfAfter countersAfter,
 SourcePromiseFineFullAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1(S.body endpoint)liveAfter selfAfter countersAfter(Some packet) /\ In endpoint visits.
Theorem receipt visits final key packet:
 S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits final->
 Returned visits key packet->SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs
 (SourceParallelInstallBody.promises(S.body final))key packet.
Proof.
 intros Shared(selfPacket & s & liveBefore & selfBefore & countersBefore & t0 & ts & te & t1 & endpoint & liveAfter & selfAfter & countersAfter & Call & Member).
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs visits final Shared)
 as[actual[Global Visits]].
 destruct(SourcePromiseFineGlobalTrace.record_at mode fuel pins ds hash parts(length ds)actual(S.project final)(S.project endpoint)
 Global(Visits endpoint Member))as[events[History Later]].
 eapply SourcePromiseFineFullAcquire.received;[exact Call|exact History|exact Later].
Qed.
Definition Delivered visits(packets:list(option SourceParallelInstallBody.Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Returned visits key packet.
Theorem receipts visits final packets:
 S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits final->Delivered visits packets->
 SourcePromiseFinePacketReceipt.Delivered mode fuel pins ds hash parts base gate jobs(SourceParallelInstallBody.promises(S.body final))packets.
Proof.
 intros Run Calls key Inside;destruct(Calls key Inside)as[packet[At Actual]].
 exists packet;split;[exact At|eapply receipt;[exact Run|exact Actual]].
Qed.
End Program.
End SourcePromiseFineFullCaller.
