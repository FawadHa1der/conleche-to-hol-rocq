(** A retained true tryTake reply identifies the still-held publication
    ticket. Invoking publication consumes that reply before changing the
    ticket; another actor cannot consume it. No held-ticket premise is
    supplied to the initialized theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallPublicationTicks SourceInstallClaimFresh SourceTypedRefModifyReplyEvent SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefThreadFrames SourceTypedRefSwapShape SourceInstallRecordState.
Unset Implicit Arguments.
Module SourceInstallClaimReply.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module F:=SourceTypedRefThreadFrames.
Module R:=SourceInstallRecordState.
Section Payload.
Context(A:Type).
Definition Holds s:=forall who,P.threads(S.reference A s)who=P.Returned(inr true)->S.ticket A s=S.Held who.
Theorem ordinary s caller op raw:Holds s->H.invoke(R.RecordState A)bool caller op(S.reference A s)=Some raw->
 Holds(S.kept A s raw).
Proof.
 intros Before Call who Reply;cbn[S.kept S.reference S.ticket]in Reply|-*.
 destruct(Nat.eq_dec who caller)as[Same|Different].
 - subst who;rewrite(F.invoke_owner(R.RecordState A)bool(S.reference A s)caller op raw Call)in Reply;destruct op;discriminate.
 - apply Before;rewrite<-(F.invoke_other(R.RecordState A)bool(S.reference A s)caller op raw Call who Different);exact Reply.
Qed.
Theorem published s caller packet out:Holds s->S.publish A caller packet s=Some out->Holds out.
Proof.
 intros Before Call;unfold S.publish in Call.
 destruct(S.ticket A s)as[|owner|owner|]eqn:Ticket;try discriminate.
 destruct(owner=?caller)eqn:Same;[apply Nat.eqb_eq in Same;subst owner|discriminate].
 destruct(H.invoke(R.RecordState A)bool caller(H.Swap(R.Done A packet))(S.reference A s))as[raw|]eqn:Invoke;[|discriminate].
 injection Call as Equal;subst out;intros who Reply;cbn[S.reference S.ticket]in Reply|-*.
 destruct(Nat.eq_dec who caller)as[Same|Different].
 - subst who;rewrite(F.invoke_owner(R.RecordState A)bool(S.reference A s)caller(H.Swap(R.Done A packet))raw Invoke)in Reply;discriminate.
 - rewrite(F.invoke_other(R.RecordState A)bool(S.reference A s)caller(H.Swap(R.Done A packet))raw Invoke who Different)in Reply.
   pose proof(Before who Reply)as Held;rewrite Ticket in Held;injection Held as Equal;exfalso;apply Different;symmetry;exact Equal.
Qed.
Theorem advanced s caller raw event:S.Valid A s->Holds s->P.tick caller(S.reference A s)=Some(raw,event)->
 Holds(S.observed A s raw event).
Proof.
 intros Valid Before Tick who Reply;rewrite SourceInstallPublicationTicks.reference_observed in Reply.
 destruct(SourceTypedRefModifyReplyEvent.tick(R.RecordState A)bool(S.reference A s)caller raw event who true Tick Reply)
 as[Old|[old[next Event]]].
 - pose proof(Before who Old)as Held.
   destruct event as[|reader value|actor old answer next|actor old next];try exact Held.
   + destruct answer;[|exact Held].
     assert(Claim:S.Step A s(P.Modify actor old true next)(S.observed A s raw(P.Modify actor old true next))).
     { eapply S.tick;unfold S.advance;rewrite Tick;reflexivity. }
     pose proof(SourceInstallClaimFresh.origin A s actor old next _ Valid Claim)as Unclaimed;rewrite Held in Unclaimed;discriminate.
   + destruct Valid as[value[Good[Safe[Nonfree[Aligned Ledger]]]]].
     pose proof(SourceTypedRefSwapShape.swapped(R.RecordState A)bool(S.reference A s)caller raw actor old next Tick)as Waiting.
     pose proof(Aligned actor next Waiting)as Publishing;rewrite Held in Publishing;discriminate.
 - subst event;reflexivity.
Qed.
Theorem step s event out:S.Valid A s->Holds s->S.Step A s event out->Holds out.
Proof.
 intros Valid Before Run;destruct Run as[s caller out Call|s caller out Call|s caller packet out Call|s caller out event Call].
 - unfold S.get in Call;destruct(H.invoke(R.RecordState A)bool caller H.Get(S.reference A s))as[raw|]eqn:Invoke;[|discriminate].
   injection Call as Equal;subst out;eapply ordinary;[exact Before|exact Invoke].
 - unfold S.take in Call;destruct(H.invoke(R.RecordState A)bool caller(H.ModifyGet(R.take A))(S.reference A s))as[raw|]eqn:Invoke;[|discriminate].
   injection Call as Equal;subst out;eapply ordinary;[exact Before|exact Invoke].
 - eapply published;[exact Before|exact Call].
 - unfold S.advance in Call;destruct(P.tick caller(S.reference A s))as[[raw ev]|]eqn:Tick;[|discriminate].
   injection Call as Equal Event;subst out event;eapply advanced;[exact Valid|exact Before|exact Tick].
Qed.
Theorem history s events out:S.Runs A s events out->S.Valid A s->Holds s->Holds out.
Proof.
 intro Run;induction Run;intros Valid Before;[exact Before|].
 apply IHRun;[eapply SourceInstallPublicationPreservation.step;eassumption|eapply step;eassumption].
Qed.
Theorem initialized events out who:S.Runs A(S.initial A)events out->
 P.threads(S.reference A out)who=P.Returned(inr true)->S.ticket A out=S.Held who.
Proof.
 intro Run;apply(history _ _ _ Run(S.initialized A));intros owner Reply;discriminate.
Qed.
End Payload.
End SourceInstallClaimReply.
