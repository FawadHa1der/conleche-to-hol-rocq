(** Once set(done q) has consumed the publication ticket, subsequent
    actual reads and claims retain that exact packet. No second writer
    or outstanding swap is compatible with the checked control state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallRecordState SourceInstallClaimHistory SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSwapShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDonePersistence.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Module C:=SourceInstallClaimHistory.
Section Payload.
Context(A:Type).
Definition EventValue q(event:P.Event(R.RecordState A)bool):=match event with
 |P.Silent=>True|P.Read _ value=>value=R.Done A q
 |P.Modify _ old answer next=>old=R.Done A q /\ answer=false /\ next=R.Done A q
 |P.Swapped _ _ _=>False end.
Theorem step q s event out:S.Valid A s->S.ticket A s=S.Spent->
 P.Good(R.Done A q)(S.reference A s)->S.Step A s event out->
 S.ticket A out=S.Spent /\ P.Good(R.Done A q)(S.reference A out) /\ EventValue q event.
Proof.
 intros Valid Spent Good Run;destruct Run as[s who out Read|s who out Take|s who next out Write|s who out event Tick].
 - unfold S.get in Read;destruct(H.invoke(R.RecordState A)bool who H.Get(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Read as Out;subst out;split;[exact Spent|split;[eapply H.invoke_valid;[exact Good|exact Call]|exact I]].
 - unfold S.take in Take;destruct(H.invoke(R.RecordState A)bool who(H.ModifyGet(R.take A))(S.reference A s))as[raw|]eqn:Call;[|discriminate].
   injection Take as Out;subst out;split;[exact Spent|split;[eapply H.invoke_valid;[exact Good|exact Call]|exact I]].
 - unfold S.publish in Write;rewrite Spent in Write;discriminate.
 - unfold S.advance in Tick;destruct(P.tick who(S.reference A s))as[[raw ev]|]eqn:Call;[|discriminate].
   injection Tick as Out Event;subst out event.
   destruct Valid as[value[Stored[Safe[Nonfree[Aligned Ledger]]]]].
   destruct(P.refinement(R.RecordState A)bool(R.Done A q)(S.reference A s)who raw ev Good Call)as[next[Seen Next]].
   destruct(C.tick_safe A(S.reference A s)who raw ev Safe Call)as[NextSafe Allowed].
   destruct ev as[|caller read|caller old answer new|caller old new];cbn[P.Observe C.AllowedEvent]in Seen,Allowed.
   + subst next;split;[exact Spent|split;[exact Next|exact I]].
   + destruct Seen as[Read Same];subst read next;split;[exact Spent|split;[exact Next|reflexivity]].
   + destruct Seen as[Old Same];subst old next;cbn[R.take]in Allowed;injection Allowed as Answer New;subst answer new.
     split;[exact Spent|split;[exact Next|repeat split;reflexivity]].
   + pose proof(SourceTypedRefSwapShape.swapped(R.RecordState A)bool(S.reference A s)who raw caller old new Call)as Pending.
     pose proof(Aligned caller new Pending)as Impossible;rewrite Spent in Impossible;discriminate.
Qed.
Theorem history q s events out:S.Runs A s events out->S.Valid A s->S.ticket A s=S.Spent->
 P.Good(R.Done A q)(S.reference A s)->
 S.Valid A out /\ S.ticket A out=S.Spent /\ P.Good(R.Done A q)(S.reference A out) /\ Forall(EventValue q)events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intros Valid Spent Good.
 - split;[exact Valid|split;[exact Spent|split;[exact Good|constructor]]].
 - destruct(step q s event mid Valid Spent Good First)as[SpentMid[GoodMid Event]].
   destruct(IH(SourceInstallPublicationPreservation.step A s event mid Valid First)SpentMid GoodMid)as[Last[SpentLast[GoodLast All]]].
   split;[exact Last|split;[exact SpentLast|split;[exact GoodLast|constructor;assumption]]].
Qed.
End Payload.
End SourceInstallDonePersistence.
Print Assumptions SourceInstallDonePersistence.history.
