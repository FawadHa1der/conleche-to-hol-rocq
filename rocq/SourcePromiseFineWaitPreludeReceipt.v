(** The immediate completed-read branch of waitDone carries the same
    actual initialized record provenance as a returning sleep iteration. *)
From ConLeche Require Import Syntax SourceParallelWaitPrelude SourceParallelInstallBody
 SourcePromiseFineHistory SourcePromiseFinePacketReceipt SourceInstallPublicationArray
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueActorPeek.
Unset Implicit Arguments.
Module SourcePromiseFineWaitPreludeReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem received who key packet s time out final n events:
 SourceParallelWaitPrelude.Call ds hash base gate jobs who key s time out(SourceParallelWaitPrelude.Returned(Some packet))->
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 unfold SourceParallelWaitPrelude.Call.
 destruct(List.nth_error(SourceSchedulerQueueActorPeek.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key)as[cell|].
 - intros(observed & answer & Read & Actual & Promises & Waiting & Mutex & Branch)History.
   destruct answer as[value|].
   + destruct Branch as[Out Equal];injection Equal as Equal;subst value out.
     eapply SourcePromiseFinePacketReceipt.observed;[exact History|exact Actual].
   + destruct Branch as[Announced Impossible];discriminate.
 - intros[Out Impossible];discriminate.
Qed.
End Program.
End SourcePromiseFineWaitPreludeReceipt.
