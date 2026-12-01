(** Every returning complete waitDone execution obtains its packet
    from the actual final read, including immediate and repeated waits. *)
From ConLeche Require Import Syntax SourcePromiseFineWaitDone SourcePromiseFineWaitPreludeReceipt SourcePromiseFineWaitReceipt
 SourcePromiseFineHistory SourcePromiseFinePacketReceipt SourceParallelInstallBody SourceInstallPublicationArray
 SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseFineWaitDoneReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem received who key packet s counters out countersAfter final n events:
 SourcePromiseFineWaitDone.Call mode fuel pins ds hash parts base gate jobs who key s counters out countersAfter(Some packet)->
 SourcePromiseFineHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial SourceParallelInstallBody.Packet n)
 events(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out))->
 SourcePromiseFinePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 remember(Some packet)as result eqn:Result;intro Run.
 destruct Run as[s counters time out observed Prelude|s counters time entered started out countersAfter observed Prelude Loop];intro History.
 - subst observed;eapply SourcePromiseFineWaitPreludeReceipt.received;[exact Prelude|exact History].
 - injection Result as Equal;subst observed.
   destruct(SourcePromiseFineWaitDone.last mode fuel pins ds hash parts base gate jobs who key started entered counters out countersAfter packet Loop)
   as[checked[previous[finished Last]]].
   eapply SourcePromiseFineWaitReceipt.received;[exact Last|exact History].
Qed.
End Program.
End SourcePromiseFineWaitDoneReceipt.
