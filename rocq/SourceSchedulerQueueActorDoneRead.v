(** Shared peekDone after a completed publication reads the exact stored
    packet. The actual per-record trace supplies the immutable read law. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDonePackets SourceInstallDoneArray SourceInstallDoneRead SourceInstallDonePersistence
 SourceSchedulerQueueActorPeek SourceInstallRecordState SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorDoneRead.
Theorem actual(V:Type)who key packet s out answer:
 SourceSchedulerDonePackets.Holds V key packet s->SourceSchedulerQueueActorPeek.Result V who key s out answer->
 answer=Some packet /\ SourceSchedulerDonePackets.Holds V key packet out.
Proof.
 intros(cell & At & Valid & Spent & Good)Read;unfold SourceSchedulerQueueActorPeek.Result in Read.
 change(nth_error(SourceSchedulerQueueActorPeek.records V s)key=Some cell)in At;rewrite At in Read.
 destruct Read as(after & events & value & Get & Trace & Answer & Lookup & Reply).
 destruct(SourceInstallDoneRead.actual V packet who cell events after value Valid Spent Good Trace Get)as[Value[AfterSpent AfterGood]].
 split;[rewrite Answer,Value;reflexivity|].
 exists after;split;[exact Lookup|split;[|split;assumption]].
 exact(proj1(SourceInstallDonePersistence.history V packet cell _ after Trace Valid Spent Good)).
Qed.
End SourceSchedulerQueueActorDoneRead.
Print Assumptions SourceSchedulerQueueActorDoneRead.actual.
