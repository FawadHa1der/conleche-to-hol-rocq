(** An actual fresh get after completed publication returns the exact
    published packet, even when other legal record operations overlap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceTypedRefGetCall SourceTypedRefReplyEvent SourceInstallDonePersistence.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDoneRead.
Theorem actual(A:Type)q who before events after value:
 SourceInstallPublicationControl.Valid A before->
 SourceInstallPublicationControl.ticket A before=SourceInstallPublicationControl.Spent->
 SourceTypedRefProtocol.Good(SourceInstallRecordState.Done A q)(SourceInstallPublicationControl.reference A before)->
 SourceInstallPublicationControl.Runs A before(SourceTypedRefProtocol.Silent::map snd events)after->
 SourceTypedRefGetCall.Call(SourceInstallRecordState.RecordState A)bool who(SourceInstallPublicationControl.reference A before)events(SourceInstallPublicationControl.reference A after)value->
 value=SourceInstallRecordState.Done A q /\ SourceInstallPublicationControl.ticket A after=SourceInstallPublicationControl.Spent /\
 SourceTypedRefProtocol.Good(SourceInstallRecordState.Done A q)(SourceInstallPublicationControl.reference A after).
Proof.
 intros Valid Spent Good Trace Call.
 destruct(SourceInstallDonePersistence.history A q before _ after Trace Valid Spent Good)as[AfterValid[AfterSpent[AfterGood All]]].
 destruct(SourceTypedRefReplyEvent.fresh_get(SourceInstallRecordState.RecordState A)bool who _ events _ value Call)as[event[Member Release]].
 assert(Event:SourceInstallDonePersistence.EventValue A q event).
 { rewrite Forall_forall in All;apply All;right;exact Member. }
 split;[|split;assumption].
 destruct Release as[Read|[next Swap]];subst event;[exact Event|contradiction].
Qed.
End SourceInstallDoneRead.
Print Assumptions SourceInstallDoneRead.actual.
