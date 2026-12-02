(** A publication property follows the actual pending swap into the released
    record value. The property is established by the publishing caller and
    is preserved by interleaved reads, claims and reference ticks. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallRecordState SourceInstallClaimHistory
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSwapShape SourceInstallPublicationTicks.
Unset Implicit Arguments.
Module SourceInstallPacketPredicate.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type)(Property:V->Prop).
Definition Value value:=forall packet,value=R.Done V packet->Property packet.
Definition Pending s:=forall who next,P.threads(S.reference V s)who=P.WaitingSwap next->Value next.
Definition Holds s:=(exists value,P.Good value(S.reference V s) /\ Value value) /\ Pending s.
Theorem initial:Holds(S.initial V).
Proof. split;[exists(R.Free V);split;[apply P.initial_good|intros;discriminate]|intros;discriminate]. Qed.
Theorem ordinary s who op raw:Holds s->SourceTypedRefSwapShape.NoSwap(R.RecordState V)bool(H.waiting(R.RecordState V)bool op)->
 H.invoke(R.RecordState V)bool who op(S.reference V s)=Some raw->Holds(S.kept V s raw).
Proof.
 intros[[value[Good Correct]]PendingBefore]NoSwap Call;split.
 - exists value;split;[eapply H.invoke_valid;[exact Good|exact Call]|exact Correct].
 - intros observer next At;apply(PendingBefore observer next);eapply SourceTypedRefSwapShape.invoked;[exact NoSwap|exact Call|exact At].
Qed.
Theorem published s who packet out:Holds s->Property packet->S.publish V who packet s=Some out->Holds out.
Proof.
 intros[[value[Good Correct]]PendingBefore]PropertyPacket Run;unfold S.publish in Run.
 destruct(S.ticket V s)as[|owner|owner|];try discriminate;destruct(owner=?who);[|discriminate].
 destruct(H.invoke(R.RecordState V)bool who(H.Swap(R.Done V packet))(S.reference V s))as[raw|]eqn:Call;[|discriminate].
 injection Run as Out;subst out;split.
 - exists value;split;[eapply H.invoke_valid;[exact Good|exact Call]|exact Correct].
 - intros observer next At;cbn[S.reference]in At;unfold H.invoke in Call.
   destruct(P.threads(S.reference V s)who);try discriminate;injection Call as Raw;subst raw;cbn[P.update P.threads]in At;
   destruct(Nat.eq_dec observer who)as[Equal|Different].
   + subst observer;rewrite P.same in At;injection At as Equal;subst next;intros payload Same;injection Same as Same;subst payload;exact PropertyPacket.
   + rewrite P.other in At by exact Different;exact(PendingBefore observer next At).
   + subst observer;rewrite P.same in At;injection At as Equal;subst next;intros payload Same;injection Same as Same;subst payload;exact PropertyPacket.
   + rewrite P.other in At by exact Different;exact(PendingBefore observer next At).
Qed.
Definition Released(event:P.Event(R.RecordState V)bool):=match event with
 |P.Swapped _ _ next=>Value next|_=>True end.
Lemma taken value answer next:Value value->(answer,next)=R.take V value->Value next.
Proof.
 intros Correct Call;destruct value;cbn[R.take]in Call;injection Call as Answer Next;subst answer next;
 intros packet Equal;try discriminate;apply Correct;exact Equal.
Qed.
Theorem advanced s who raw event:Holds s->SourceInstallClaimHistory.Safe V(S.reference V s)->
 P.tick who(S.reference V s)=Some(raw,event)->Holds(S.observed V s raw event) /\ Released event.
Proof.
 intros[[value[Good Correct]]PendingBefore]Safe Tick.
 destruct(P.refinement(R.RecordState V)bool value(S.reference V s)who raw event Good Tick)as[next[Observe NextGood]].
 destruct(SourceInstallClaimHistory.tick_safe V(S.reference V s)who raw event Safe Tick)as[AfterSafe Allowed].
 assert(Values:Value next /\ Released event).
 { destruct event as[|caller read|caller old answer new|caller old new];cbn[P.Observe SourceInstallClaimHistory.AllowedEvent]in Observe,Allowed.
   - subst next;split;[exact Correct|exact I].
   - destruct Observe as[Read Equal];subst next;split;[exact Correct|exact I].
   - destruct Observe as[Old Next];subst old next;split;[eapply taken;[exact Correct|exact Allowed]|exact I].
   - pose proof(SourceTypedRefSwapShape.swapped(R.RecordState V)bool(S.reference V s)who raw caller old new Tick)as Waiting.
     pose proof(PendingBefore caller new Waiting)as New;destruct Observe as[Old Next];subst next.
     split;exact New. }
 destruct Values as[NextCorrect EventCorrect];split;[|exact EventCorrect].
 unfold Holds,Pending;rewrite SourceInstallPublicationTicks.reference_observed;split;[exists next;split;assumption|].
 intros observer after At;apply(PendingBefore observer after).
 exact(proj1(SourceTypedRefSwapShape.survivor(R.RecordState V)bool(S.reference V s)who raw event Tick observer after At)).
Qed.
End Payload.
End SourceInstallPacketPredicate.
Print Assumptions SourceInstallPacketPredicate.published.
Print Assumptions SourceInstallPacketPredicate.advanced.
