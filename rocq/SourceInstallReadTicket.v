(** Reading or invoking tryTake preserves the current publication
    ticket, including when the invoking thread already holds it. *)
From ConLeche Require Import SourceInstallPublicationControl SourceTypedRefHistory SourceInstallRecordState.
Unset Implicit Arguments.
Module SourceInstallReadTicket.
Section Payload.
Context(A:Type).
Theorem get before owner after:SourceInstallPublicationControl.get A owner before=Some after->
 SourceInstallPublicationControl.ticket A after=SourceInstallPublicationControl.ticket A before.
Proof.
 unfold SourceInstallPublicationControl.get.
 destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner SourceTypedRefHistory.Get
  (SourceInstallPublicationControl.reference A before));[|discriminate].
 intro Run;injection Run as Equal;subst after;reflexivity.
Qed.
Theorem take before owner after:SourceInstallPublicationControl.take A owner before=Some after->
 SourceInstallPublicationControl.ticket A after=SourceInstallPublicationControl.ticket A before.
Proof.
 unfold SourceInstallPublicationControl.take.
 destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner
  (SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))(SourceInstallPublicationControl.reference A before));[|discriminate].
 intro Run;injection Run as Equal;subst after;reflexivity.
Qed.
End Payload.
End SourceInstallReadTicket.
