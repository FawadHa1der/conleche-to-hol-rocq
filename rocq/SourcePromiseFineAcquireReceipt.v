(** The literal first-read acquisition returns either its retained
    existing packet or the executed timed self-install packet. Actual
    record and promise histories justify both routes in one later view. *)
From ConLeche Require Import Syntax SourcePromiseCommitAcquire SourcePromiseCommitClaim SourcePromiseFineSelfReceipt
 SourcePromiseFineHistory SourcePromiseFinePacketReceipt SourceParallelInstallBody
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceInstallPublicationArray SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseFineAcquireReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem received key selfPacket packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter final n events:
 SourcePromiseCommitAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1 out liveAfter selfAfter countersAfter(SourcePromiseCommitAcquire.Available packet)->
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->
 SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 intros(observed & answer & Peeked & PeekResult & Promises & WaitRef & Mutex & Branch)History Later.
 destruct answer as[value|].
 - destruct Branch as[Result[Out[Live[Self Counters]]]];subst out.
   injection Result as Equal;subst value.
   eapply SourcePromiseFinePacketReceipt.observed;[exact History|exact PeekResult].
 - destruct Branch as[decision[Claim Result]];destruct decision.
   + injection Result as Equal;subst packet.
     destruct Claim as(claimed & taken & Claimed & ClaimResult & SamePromises & SameWait & SameMutex & ClaimBranch).
     destruct taken.
     * destruct ClaimBranch as[Decision Installed].
       eapply SourcePromiseFineSelfReceipt.received;[exact Installed|exact Later].
     * destruct ClaimBranch as[Impossible Rest];discriminate.
   + discriminate.
Qed.
End Program.
End SourcePromiseFineAcquireReceipt.
