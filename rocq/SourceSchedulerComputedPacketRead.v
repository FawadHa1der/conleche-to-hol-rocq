(** A real successful peekDone returns the computed packet when its
    indexed record history follows the checked computation discipline.
    This uses the actual retained reply, so it does not assume the
    reference is still occupied by the value observed by that reader. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallComputedArray SourceInstallPublicationArray
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceSchedulerQueueActorPeek SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourceSchedulerComputedPacketRead.
Section Payload.
Context(V:Type)(expected:nat->V).
Theorem peek n events s out who key packet:
 SourceInstallComputedArray.Runs V expected(SourceInstallPublicationArray.initial V n)events
 (SourceSchedulerQueueActorPacketOrigin.records V out)->
 SourceSchedulerQueueActorPeek.Result V who key s out(Some packet)->packet=expected key.
Proof.
 intros History Read;unfold SourceSchedulerQueueActorPeek.Result in Read.
 destruct(nth_error(SourceSchedulerQueueActorPeek.records V s)key)as[before|];[|destruct Read as[Impossible Same];discriminate].
 destruct Read as(after & ticks & value & Get & Trace & Answer & Lookup & Reply).
 destruct value as[| |observed];cbn[SourceInstallRecordState.peek]in Answer;try discriminate.
 injection Answer as Equal;subst observed.
 eapply SourceInstallComputedArray.replied;[exact History|exact Lookup|exact Reply].
Qed.
End Payload.
End SourceSchedulerComputedPacketRead.
Print Assumptions SourceSchedulerComputedPacketRead.peek.
