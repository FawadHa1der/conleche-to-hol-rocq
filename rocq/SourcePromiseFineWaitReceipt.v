(** A returning held-lock waitDone iteration carries its retained real
    read through unlock, announcement reset and accounting. The actual
    indexed worker history derives the packet supplied to commit. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitIteration
 SourceParallelWaitFinish SourcePromiseFineHistory SourcePromiseFinePacketReceipt
 SourceInstallPublicationArray SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseFineWaitReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem received who key packet s countersBefore t0 t1 out countersAfter final n events:
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter
 (SourceParallelWaitIteration.Returned packet)->
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 intros(observed & answer & Read & Actual & Promises & Waiting & Mutex & Branch)History.
 destruct answer as[value|].
 - destruct Branch as[Finish Result];injection Result as Equal;subst value.
   destruct Finish as(resetEvents & old & counterEvents & actual & Unlock & Swap & Clock & Counters & SamePromises & SameScheduler).
   rewrite SameScheduler in History.
   eapply SourcePromiseFinePacketReceipt.observed;[exact History|exact Actual].
 - destruct Branch as[Wait[Frame[SameCounters Impossible]]];discriminate.
Qed.
End Program.
End SourcePromiseFineWaitReceipt.
