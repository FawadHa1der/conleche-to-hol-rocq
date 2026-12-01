(** Complete commit acquisition follows peek/claim/self-install, or the
    literal complete waitDone call after a failed claim. Counter state is
    threaded through that call; the self-install branch never waits. *)
From ConLeche Require Import Syntax SourcePromiseCommitAcquire SourcePromiseSelfTimed SourcePromiseFineWaitDone
 SourceParallelInstallBody SourcePromiseFineAcquireReceipt SourcePromiseFineWaitDoneReceipt
 SourcePromiseFineHistory SourcePromiseFinePacketReceipt SourcePromiseArrayHistory SourceDeferredPromiseLookup
 SourceInstallPublicationArray SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseFineFullAcquire.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call key selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter result:=
 exists acquired liveMid selfMid countersMid decision,
 SourcePromiseCommitAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1 acquired liveMid selfMid countersMid decision /\
 match decision with
 |SourcePromiseCommitAcquire.Available packet=>out=acquired /\ liveAfter=liveMid /\ selfAfter=selfMid /\ countersAfter=countersMid /\ result=Some packet
 |SourcePromiseCommitAcquire.Waiting=>liveAfter=liveMid /\ selfAfter=selfMid /\
 SourcePromiseFineWaitDone.Call mode fuel pins ds hash parts base gate jobs(SourcePromiseSelfTimed.caller liveBefore)key
 acquired countersMid out countersAfter result end.
Theorem received key selfPacket packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter final n events:
 Call key selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter(Some packet)->
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->
 SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 intros(acquired & liveMid & selfMid & countersMid & decision & Acquire & Branch)History Later.
 destruct decision as[observed|].
 - destruct Branch as[Out[Live[Self[Counters Equal]]]];injection Equal as Equal;subst observed out.
   eapply SourcePromiseFineAcquireReceipt.received;[exact Acquire|exact History|exact Later].
 - destruct Branch as[Live[Self Wait]].
   eapply SourcePromiseFineWaitDoneReceipt.received;[exact Wait|exact History].
Qed.
End Program.
End SourcePromiseFineFullAcquire.
