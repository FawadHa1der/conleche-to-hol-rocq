(** Publishing through an actual claimed ticket preserves every previously
    available observer, not merely the publishing caller.
    An actual caller-owned publication ticket authorizes set(done q).
    The shared reference exchange completes after any existing owner
    releases, stores the real result, and consumes the ticket exactly once.
    Computation, promise and commit-notification order remain caller work. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation SourceInstallPublicationTicks
 SourceInstallTakeProgress SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAnySwapProgress SourceTypedRefAvailableFrames SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublishObservers.
Module S:=SourceInstallPublicationControl.
Module L:=SourceInstallPublicationTicks.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Theorem spent s who old value out:S.Step V s(P.Swapped who old value)out->S.ticket V out=S.Spent.
Proof.
 intro Step;inversion Step as[| | |start caller final ev Tick];subst.
 unfold S.advance in Tick;destruct(P.tick caller(S.reference V s))as[[raw event]|];try discriminate.
 injection Tick as Equal Event;subst out event;reflexivity.
Qed.
Theorem complete s who value:S.Valid V s->SourceInstallTakeProgress.Available V who s->S.ticket V s=S.Held who->exists prefix out old,
 S.Runs V s(prefix++[P.Swapped who old(R.Done V value)])out /\ length prefix<=3 /\ S.Valid V out /\
 P.cell(S.reference V out)=Some(R.Done V value) /\ P.threads(S.reference V out)who=P.Returned(inl old) /\ S.ticket V out=S.Spent /\
 (forall observer,SourceInstallTakeProgress.Available V observer s->SourceInstallTakeProgress.Available V observer out).
Proof.
 intros Before Available Ticket.
 set(raw:=P.update(S.reference V s)who(P.WaitingSwap(R.Done V value))).
 assert(Invoke:H.invoke(R.RecordState V)bool who(H.Swap(R.Done V value))(S.reference V s)=Some raw).
 { unfold H.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(mid:=S.mkState V raw(S.Publishing who)(S.completed V s)).
 assert(Call:S.publish V who value s=Some mid)by(unfold S.publish;rewrite Ticket,Nat.eqb_refl,Invoke;reflexivity).
 assert(First:S.Step V s P.Silent mid)by(eapply S.write;exact Call).
 pose proof(SourceInstallPublicationPreservation.step V s P.Silent mid Before First)as MidValid.
 assert(Waiting:P.threads(S.reference V mid)who=P.WaitingSwap(R.Done V value))by(unfold mid,raw,P.update;cbn[S.reference P.threads];apply P.same).
 destruct MidValid as[current[Good Rest]].
 destruct(SourceTypedRefAnySwapProgress.complete(R.RecordState V)bool(S.reference V mid)who(R.Done V value)current Good Waiting)
 as[prefix[rawOut[old[Ticks[Bound[Cell Reply]]]]]].
 destruct(L.lift V _ _ _ Ticks mid eq_refl)as[out[Run Reference]].
 rewrite map_app in Run;cbn[map snd]in Run.
 assert(Whole:S.Runs V s((P.Silent::map snd prefix)++[P.Swapped who old(R.Done V value)])out)by(eapply S.more;[exact First|exact Run]).
 exists(P.Silent::map snd prefix),out,old;split;[exact Whole|split;[cbn[length];rewrite length_map;lia|split]].
 - eapply L.valid;[exact Whole|exact Before].
 - split;[rewrite Reference;exact Cell|split;[rewrite Reference;exact Reply|split]].
   + destruct(L.last V s(P.Silent::map snd prefix)(P.Swapped who old(R.Done V value))out Whole)as[last Last].
     eapply spent;exact Last.
   + intros observer Ready;destruct(Nat.eq_dec observer who)as[Equal|Different].
     * subst observer;right;exists(inl old);rewrite Reference;exact Reply.
     * assert(MidReady:SourceTypedRefGetCall.Available(R.RecordState V)bool observer(S.reference V mid)).
       { eapply SourceTypedRefAvailableFrames.invoke;[exact Invoke|exact Different|exact Ready]. }
       pose proof(SourceTypedRefAvailableFrames.ticks(R.RecordState V)bool(S.reference V mid)_ rawOut Ticks observer MidReady)as Same.
       change(SourceTypedRefGetCall.Available(R.RecordState V)bool observer(S.reference V out)).
       unfold SourceTypedRefGetCall.Available;rewrite Reference,Same;exact MidReady.
Qed.
End Payload.
End SourceInstallPublishObservers.
Print Assumptions SourceInstallPublishObservers.complete.
