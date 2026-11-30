(** The actual rich computation and promise publication authorize the
    packet argument of a fine-grained record write. Equality to the
    canonical packet is proved from that computation, not supplied.
    The logical read prefix and fresh own promise remain explicit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticClaimedPacket SourceDiagnosticInstallPublication
 SourceDiagnosticPromiseView SourceDiagnosticConstructedInstall SourceDiagnosticInstallPacket
 SourceWorkerSlotPrefix SourcePromiseProtocol SourceInstallPublicationControl SourceInstallComputedControl
 SourceInstallComputedArray SourceInstallComputedCalls SourceInstallTakeProgress
 SourceTypedRefProtocol SourceInstallRecordState ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticComputedPublication.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Theorem computed states next owner key:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next->
 SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key=
 SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key.
Proof.
 intros Parts Inside Fresh Before Published.
 destruct(SourceDiagnosticClaimedPacket.complete mode fuel pins ds hash parts states owner key Parts Inside Fresh Before)
 as(after & Actual & Exact & Prefix & Others).
 rewrite Published in Actual;injection Actual as Equal;subst after;exact Exact.
Qed.
Theorem invoked states next owner key cell out:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next->
 SourceInstallPublicationControl.publish Packet owner(SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key)cell=Some out->
 SourceInstallComputedControl.Step Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)cell SourceTypedRefProtocol.Silent out.
Proof.
 intros Parts Inside Fresh Before Published Invoked.
 rewrite(computed states next owner key Parts Inside Fresh Before Published)in Invoked.
 eapply SourceInstallComputedControl.publish;exact Invoked.
Qed.
Theorem indexed states next owner key refs cell out:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next->
 nth_error refs key=Some cell->
 SourceInstallPublicationControl.publish Packet owner(SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key)cell=Some out->
 SourceInstallComputedArray.Step Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts)
 refs(key,SourceTypedRefProtocol.Silent)(ExportRoundsSet.set(SourceInstallPublicationControl.State Packet)refs key out).
Proof.
 intros Parts Inside Fresh Before Published At Invoked;eapply SourceInstallComputedArray.indexed;[exact At|].
 eapply invoked;[exact Parts|exact Inside|exact Fresh|exact Before|exact Published|exact Invoked].
Qed.
Theorem complete states owner key cell:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceInstallPublicationControl.Valid Packet cell->SourceInstallTakeProgress.Available Packet owner cell->
 SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held owner->exists next events out old,
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next /\
 SourceInstallComputedControl.Runs Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)cell events out /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference Packet out)=
 Some(SourceInstallRecordState.Done Packet(SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key)) /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference Packet out)owner=SourceTypedRefProtocol.Returned(inl old) /\
 SourceInstallPublicationControl.ticket Packet out=SourceInstallPublicationControl.Spent.
Proof.
 intros Parts Inside Fresh Before Valid Available Ticket.
 destruct(SourceDiagnosticClaimedPacket.complete mode fuel pins ds hash parts states owner key Parts Inside Fresh Before)
 as(next & Published & Exact & Prefix & Others).
 destruct(SourceInstallComputedCalls.publish Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)cell owner Valid Available Ticket)
 as(prefix & out & old & Trace & Bound & After & Stored & Reply & Spent).
 exists next,(prefix++[SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key))]),out,old.
 split;[exact Published|split;[exact Trace|split;[rewrite Exact;exact Stored|split;assumption]]].
Qed.
End Program.
End SourceDiagnosticComputedPublication.
Print Assumptions SourceDiagnosticComputedPublication.computed.
Print Assumptions SourceDiagnosticComputedPublication.indexed.
Print Assumptions SourceDiagnosticComputedPublication.complete.
