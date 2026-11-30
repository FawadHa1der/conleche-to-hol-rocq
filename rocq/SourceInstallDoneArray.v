(** Completed packet identity is retained by every actual indexed record
    history, including calls on other records. Validity travels with the
    selected completed record. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallRecordState SourceTypedRefProtocol SourceInstallDonePersistence.
Unset Implicit Arguments.
Module SourceInstallDoneArray.
Section Payload.
Context(V:Type).
Definition Holds key packet refs:=exists cell,nth_error refs key=Some cell /\
 SourceInstallPublicationControl.Valid V cell /\ SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Spent /\
 SourceTypedRefProtocol.Good(SourceInstallRecordState.Done V packet)(SourceInstallPublicationControl.reference V cell).
Theorem stored key packet refs cell:nth_error refs key=Some cell->SourceInstallPublicationControl.Valid V cell->
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference V cell)=Some(SourceInstallRecordState.Done V packet)->
 SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Spent->Holds key packet refs.
Proof.
 intros At Valid Cell Spent;exists cell;split;[exact At|split;[exact Valid|split;[exact Spent|]]].
 destruct Valid as[value[Good Rest]];unfold SourceTypedRefProtocol.Good in Good|-*;rewrite Cell in Good|-*.
 destruct Good as[Equal Empty];split;[reflexivity|exact Empty].
Qed.
Theorem history key packet refs events out:SourceInstallPublicationArray.Runs V refs events out->Holds key packet refs->Holds key packet out.
Proof.
 intros Run(cell & At & Valid & Spent & Good).
 destruct(SourceInstallPublicationArray.projection V refs events out Run key cell At)as(after & Lookup & Trace).
 destruct(SourceInstallDonePersistence.history V packet cell _ after Trace Valid Spent Good)as(AfterValid & AfterSpent & AfterGood & Events).
 exists after;split;[exact Lookup|split;[exact AfterValid|split;assumption]].
Qed.
End Payload.
End SourceInstallDoneArray.
Print Assumptions SourceInstallDoneArray.history.
