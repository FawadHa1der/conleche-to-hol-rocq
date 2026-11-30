(** Publication control never recreates an unclaimed ticket. This
    backward fact holds for every actual record step, including pending
    reads, claims and publication exchanges. *)
From ConLeche Require Import SourceInstallPublicationControl SourceTypedRefProtocol SourceTypedRefHistory SourceInstallRecordState.
Unset Implicit Arguments.
Module SourceInstallUnclaimed.
Section Payload.
Context(A:Type).
Theorem step s event out:SourceInstallPublicationControl.Step A s event out->
 SourceInstallPublicationControl.ticket A out=SourceInstallPublicationControl.Unclaimed->
 SourceInstallPublicationControl.ticket A s=SourceInstallPublicationControl.Unclaimed.
Proof.
 intro Run;destruct Run as[s owner out Read|s owner out Take|s owner q out Write|s owner out event Tick].
 - unfold SourceInstallPublicationControl.get in Read;destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner SourceTypedRefHistory.Get(SourceInstallPublicationControl.reference A s));[|discriminate].
   injection Read as Equal;subst out;exact(fun x=>x).
 - unfold SourceInstallPublicationControl.take in Take;destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))(SourceInstallPublicationControl.reference A s));[|discriminate].
   injection Take as Equal;subst out;exact(fun x=>x).
 - unfold SourceInstallPublicationControl.publish in Write;destruct(SourceInstallPublicationControl.ticket A s);try discriminate;destruct(Nat.eqb owner0 owner);[|discriminate].
   destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done A q))(SourceInstallPublicationControl.reference A s));[|discriminate].
   injection Write as Equal;subst out;discriminate.
 - unfold SourceInstallPublicationControl.advance in Tick;destruct(SourceTypedRefProtocol.tick owner(SourceInstallPublicationControl.reference A s))as[[raw ev]|];[|discriminate].
   injection Tick as Equal Event;subst out event;destruct ev as[|who value|who old answer next|who old next];try destruct answer;
   cbn[SourceInstallPublicationControl.observed SourceInstallPublicationControl.kept SourceInstallPublicationControl.ticket];intro Ticket;try discriminate;exact Ticket.
Qed.
Theorem history s events out:SourceInstallPublicationControl.Runs A s events out->
 SourceInstallPublicationControl.ticket A out=SourceInstallPublicationControl.Unclaimed->
 SourceInstallPublicationControl.ticket A s=SourceInstallPublicationControl.Unclaimed.
Proof. intro Run;induction Run;intro Ticket;[exact Ticket|eapply step;[exact H|apply IHRun;exact Ticket]]. Qed.
End Payload.
End SourceInstallUnclaimed.
Print Assumptions SourceInstallUnclaimed.history.
