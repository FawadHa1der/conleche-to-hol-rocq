(** The successful caller keeps its publication permission while other
    callers inspect or try to claim the same record. Actual ticks cannot
    recreate a successful claim or complete another publisher's swap. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceInstallForeignAvailable SourceInstallPublicationControl SourceInstallClaimHistory
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSwapShape SourceInstallRecordState.
Unset Implicit Arguments.
Module SourceInstallHeldTicket.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceInstallClaimHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Theorem advanced s who caller raw event:S.Valid V s->S.ticket V s=S.Held who->
 P.tick caller(S.reference V s)=Some(raw,event)->S.ticket V(S.observed V s raw event)=S.Held who.
Proof.
 intros(value & Good & Safe & Nonfree & Aligned & Ledger)Ticket Tick.
 destruct(P.refinement(R.RecordState V)bool value(S.reference V s)caller raw event Good Tick)as(next & Seen & NextGood).
 destruct(C.tick_safe V(S.reference V s)caller raw event Safe Tick)as(NextSafe & Allowed).
 destruct event as[|owner read|owner old answer replacement|owner old replacement];try exact Ticket.
 - destruct answer;[|exact Ticket].
   cbn[P.Observe C.AllowedEvent]in Seen,Allowed;destruct Seen as[Old Next];subst old.
   assert(Different:value<>R.Free V)by(apply Nonfree;rewrite Ticket;discriminate).
   destruct value;cbn[R.take]in Allowed;[exfalso;apply Different;reflexivity|discriminate|discriminate].
 - pose proof(SourceTypedRefSwapShape.swapped(R.RecordState V)bool(S.reference V s)caller raw owner old replacement Tick)as Waiting.
   pose proof(Aligned owner replacement Waiting)as Publishing;rewrite Ticket in Publishing;discriminate.
Qed.
Theorem foreign s who event out:SourceInstallForeignAvailable.Step V who s event out->S.Valid V s->S.ticket V s=S.Held who->S.ticket V out=S.Held who.
Proof.
 intros Run Valid Ticket;destruct Run as[s owner out Different Call|s owner out Different Call|s owner value out Different Call|s owner event out Call].
 - unfold S.get in Call;destruct(H.invoke(R.RecordState V)bool owner H.Get(S.reference V s));try discriminate;injection Call as Equal;subst out;exact Ticket.
 - unfold S.take in Call;destruct(H.invoke(R.RecordState V)bool owner(H.ModifyGet(R.take V))(S.reference V s));try discriminate;injection Call as Equal;subst out;exact Ticket.
 - unfold S.publish in Call;rewrite Ticket in Call;apply Nat.eqb_neq in Different;rewrite Different in Call;discriminate.
 - unfold S.advance in Call;destruct(P.tick owner(S.reference V s))as[[raw ev]|]eqn:Tick;try discriminate.
   injection Call as Equal Event;subst out event;eapply advanced;eassumption.
Qed.
End Payload.
End SourceInstallHeldTicket.
Print Assumptions SourceInstallHeldTicket.foreign.
