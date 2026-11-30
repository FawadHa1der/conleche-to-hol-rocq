(** Unclaimed records retain their original unresolved promises. Record
    calls preserve this fact by monotonic ticket history. Publication
    may change its own promise only after consuming its claim ticket.
    Abandonment cleanup is a separate transition, outside this invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourcePromiseProtocol SourceInstallPublicationControl SourceInstallPublicationArray SourceInstallUnclaimed.
Unset Implicit Arguments.
Module SourcePromiseClaimInvariant.
Section Payload.
Context(A V:Type).
Definition Holds(states:list(SourcePromiseProtocol.State A))(records:list(SourceInstallPublicationControl.State V)):=
 forall key cell,nth_error records key=Some cell->SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Unclaimed->
 nth_error states key=Some(SourcePromiseProtocol.initial A).
Theorem initial n:Holds(repeat(SourcePromiseProtocol.initial A)n)(SourceInstallPublicationArray.initial V n).
Proof.
 intros key cell At Ticket.
 assert(Inside:key<length(SourceInstallPublicationArray.initial V n))by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceInstallPublicationArray.initial in Inside;rewrite repeat_length in Inside.
 apply nth_error_repeat;exact Inside.
Qed.
Theorem record_history states records events out:Holds states records->SourceInstallPublicationArray.Runs V records events out->Holds states out.
Proof.
 intros Before Run key after At Ticket.
 assert(Inside:key<length records).
 { rewrite<-(SourceInstallPublicationArray.length_preserved V records events out Run);apply nth_error_Some;rewrite At;discriminate. }
 destruct(nth_error records key)as[before|]eqn:Old.
 - destruct(SourceInstallPublicationArray.projection V records events out Run key before Old)as(last & Last & Trace).
   rewrite At in Last;injection Last as Equal;subst last.
   apply(Before key before Old);eapply SourceInstallUnclaimed.history;[exact Trace|exact Ticket].
 - apply nth_error_None in Old;lia.
Qed.
Theorem publication states records events out next key cell:
 Holds states records->SourceInstallPublicationArray.Runs V records events out->
 nth_error out key=Some cell->SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Spent->
 (forall other,other<>key->nth_error next other=nth_error states other)->Holds next out.
Proof.
 intros Before Run At Spent Others index after Lookup Ticket.
 destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite At in Lookup;injection Lookup as Equal;subst after;rewrite Spent in Ticket;discriminate.
 - rewrite Others by exact Different;exact(record_history states records events out Before Run index after Lookup Ticket).
Qed.
Theorem changed states records next key cell:
 Holds states records->nth_error records key=Some cell->
 SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Spent->
 (forall other,other<>key->nth_error next other=nth_error states other)->Holds next records.
Proof. intros Before At Spent Others;eapply publication;[exact Before|constructor|exact At|exact Spent|exact Others]. Qed.
End Payload.
End SourcePromiseClaimInvariant.
Print Assumptions SourcePromiseClaimInvariant.publication.
