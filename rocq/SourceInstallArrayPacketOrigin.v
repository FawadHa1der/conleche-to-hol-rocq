(** Per-record packet and retained-reply provenance lifts to the exact
    indexed publication event in the initialized shared record array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationArray SourceInstallPublicationControl SourceInstallRecordState
 SourceTypedRefProtocol SourceInstallDoneOrigin SourceInstallReplyOrigin.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallArrayPacketOrigin.
Module A:=SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Theorem selected events key event:In event(A.selected V key events)->In(key,event)events.
Proof.
 induction events as[|[index head]rest IH];cbn[A.selected];[contradiction|].
 destruct(index=?key)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst index;intros[Same|Member];[subst head;left;reflexivity|right;apply IH;exact Member].
 - intro Member;right;apply IH;exact Member.
Qed.
Theorem record n events refs key cell:A.Runs V(A.initial V n)events refs->nth_error refs key=Some cell->
 S.Runs V(S.initial V)(A.selected V key events)cell.
Proof.
 intros Run At;pose proof(A.length_preserved V _ events refs Run)as Size;unfold A.initial in Size;rewrite repeat_length in Size.
 assert(Inside:key<n)by(rewrite<-Size;apply nth_error_Some;rewrite At;discriminate).
 destruct(A.projection V _ events refs Run key(S.initial V)(A.initial_at V n key Inside))as(after & Lookup & Trace).
 rewrite At in Lookup;injection Lookup as Equal;subst after;exact Trace.
Qed.
Theorem completed n events refs key cell packet:A.Runs V(A.initial V n)events refs->nth_error refs key=Some cell->
 P.Good(R.Done V packet)(S.reference V cell)->exists who old,In(key,P.Swapped who old(R.Done V packet))events.
Proof.
 intros Run At Good;destruct(SourceInstallDoneOrigin.initialized V packet _ cell(record n events refs key cell Run At)Good)as[who[old Member]].
 exists who,old;apply selected;exact Member.
Qed.
Theorem replied n events refs key cell packet observer:A.Runs V(A.initial V n)events refs->nth_error refs key=Some cell->
 P.threads(S.reference V cell)observer=P.Returned(inl(R.Done V packet))->exists who old,In(key,P.Swapped who old(R.Done V packet))events.
Proof.
 intros Run At Reply;destruct(SourceInstallReplyOrigin.initialized V packet _ cell observer(record n events refs key cell Run At)Reply)as[who[old Member]].
 exists who,old;apply selected;exact Member.
Qed.
End Payload.
End SourceInstallArrayPacketOrigin.
Print Assumptions SourceInstallArrayPacketOrigin.completed.
Print Assumptions SourceInstallArrayPacketOrigin.replied.
