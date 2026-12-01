(** A delivered commit packet comes either from an actual retained
    peekDone reply or the completed no-mark self-install body. Both
    routes derive the packet from executed worker queries and writes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerHistory SourcePromiseSharedNoMark
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceInstallPublicationArray
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueActorPeek SourceSchedulerComputedPacketRead
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourcePredictionLookup SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromisePacketReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Inductive Receipt final key packet:Prop:=
 |observed:forall n events before after who,
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final(SourceInstallPublicationArray.initial Packet n)events
 (SourceSchedulerQueueActorPacketOrigin.records Packet after)->
 SourceSchedulerQueueActorPeek.Result Packet who key before after(Some packet)->Receipt final key packet
 |installed:forall states s waiting mutex who next out waitingOut mutexOut continuation,
 SourcePromiseSharedNoMark.Run mode fuel pins ds hash parts base gate jobs states s waiting mutex who key
 next out waitingOut mutexOut packet continuation->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot next final->Receipt final key packet.
Theorem exact final key packet:0<parts->Receipt final key packet->
 packet=SourcePromiseWorkerHistory.expected mode fuel pins ds hash parts final key.
Proof.
 intros Parts Received;destruct Received as[n events before after who History Read|states s waiting mutex who next out waitingOut mutexOut continuation Body Later].
 - eapply SourceSchedulerComputedPacketRead.peek.
   + eapply SourcePromiseWorkerHistory.history;[exact Parts|exact History].
   + exact Read.
 - eapply SourcePromiseSharedNoMark.exact;[exact Parts|exact Body|exact Later].
Qed.
Definition Delivered final(packets:list(option Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Receipt final key packet.
Theorem packets_exact final packets:0<parts->Delivered final packets->forall key,key<length ds->
 nth_error packets key=Some(Some(SourceDiagnosticInstallPacket.computed mode fuel pins ds hash
 (SourcePredictionLookup.actual ds hash parts)(SourceDiagnosticPromiseView.snapshot final)
 (SourcePublishedCommit.counters ds hash parts)key)).
Proof.
 intros Parts Receipts key Inside;destruct(Receipts key Inside)as[packet[At Received]].
 rewrite(exact final key packet Parts Received)in At;exact At.
Qed.
End Program.
End SourcePromisePacketReceipt.
