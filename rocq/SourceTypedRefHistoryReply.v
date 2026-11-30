(** A retained returned value in an actual reference history is either
    present initially or originates in an actual read/swap release. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefReplyEvent.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefHistoryReply.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Section Values.
Context(V R:Type).
Lemma invoked s caller op out observer value:H.invoke V R caller op s=Some out->P.threads out observer=P.Returned(inl value)->P.threads s observer=P.Returned(inl value).
Proof.
 intros Call Reply;destruct(Nat.eq_dec observer caller)as[Equal|Different].
 - subst observer;rewrite(SourceTypedRefThreadFrames.invoke_owner V R s caller op out Call)in Reply;destruct op;discriminate.
 - rewrite(SourceTypedRefThreadFrames.invoke_other V R s caller op out Call observer Different)in Reply;exact Reply.
Qed.
Theorem history s events out:H.Runs V R s events out->forall observer value,
 P.threads out observer=P.Returned(inl value)->P.threads s observer=P.Returned(inl value) \/
 exists event,In event events /\ SourceTypedRefReplyEvent.Released V R observer value event.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intros observer value Reply.
 - left;exact Reply.
 - destruct(IH observer value Reply)as[Middle|[ev[Member Released]]].
   + destruct First as[s caller op mid Call|s caller mid event Tick].
     * left;eapply invoked;[exact Call|exact Middle].
     * destruct(SourceTypedRefReplyEvent.tick V R s caller mid event observer value Tick Middle)as[Before|Released].
       -- left;exact Before.
       -- right;exists event;split;[left;reflexivity|exact Released].
   + right;exists ev;split;[right;exact Member|exact Released].
Qed.
End Values.
End SourceTypedRefHistoryReply.
Print Assumptions SourceTypedRefHistoryReply.history.
