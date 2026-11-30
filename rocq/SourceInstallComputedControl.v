(** Actual fine-grained record operations with the publication payload
    fixed by this record's computed result. Reads, claims and ticks may
    interleave arbitrarily; the actual ticket still authorizes a write.
    Connecting the source computation to this payload is caller work. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationPreservation SourceInstallExpectedPacket
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceInstallDoneOrigin SourceInstallReplyOrigin.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallComputedControl.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Module E:=SourceInstallExpectedPacket.
Section Payload.
Context(V:Type)(expected:V).
Inductive Step:S.State V->P.Event(R.RecordState V)bool->S.State V->Prop:=
 |read:forall s owner out,S.get V owner s=Some out->Step s P.Silent out
 |claim:forall s owner out,S.take V owner s=Some out->Step s P.Silent out
 |publish:forall s owner out,S.publish V owner expected s=Some out->Step s P.Silent out
 |tick:forall s owner out event,S.advance V owner s=Some(out,event)->Step s event out.
Inductive Runs:S.State V->list(P.Event(R.RecordState V)bool)->S.State V->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem actual_step s event out:Step s event out->S.Step V s event out.
Proof. intro Run;destruct Run;[eapply S.read|eapply S.claim|eapply S.write|eapply S.tick];eassumption. Qed.
Theorem actual s events out:Runs s events out->S.Runs V s events out.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH].
 - apply S.done.
 - eapply S.more;[apply actual_step;exact First|exact IH].
Qed.
Theorem one s event out:Step s event out->S.Valid V s->E.Holds V expected s->
 S.Valid V out /\ E.Holds V expected out /\ E.Released V expected event.
Proof.
 intros Run Valid Good;split;[eapply SourceInstallPublicationPreservation.step;[exact Valid|apply actual_step;exact Run]|].
 destruct Run as[s owner out Get|s owner out Take|s owner out Publish|s owner out event Tick].
 - unfold S.get in Get;destruct(H.invoke(R.RecordState V)bool owner H.Get(S.reference V s))as[raw|]eqn:Call;[|discriminate].
   injection Get as Out;subst out;split;[eapply E.ordinary with(op:=H.Get);[exact Good|intros;discriminate|exact Call]|exact I].
 - unfold S.take in Take;destruct(H.invoke(R.RecordState V)bool owner(H.ModifyGet(R.take V))(S.reference V s))as[raw|]eqn:Call;[|discriminate].
   injection Take as Out;subst out;split;[eapply E.ordinary with(op:=H.ModifyGet(R.take V));[exact Good|intros;discriminate|exact Call]|exact I].
 - split;[eapply E.published;[exact Good|exact Publish]|exact I].
 - unfold S.advance in Tick;destruct(P.tick owner(S.reference V s))as[[raw ev]|]eqn:Call;[|discriminate].
   injection Tick as Out Event;subst out event;destruct Valid as[value[Stored[Safe Rest]]].
   eapply E.advanced;[exact Good|exact Safe|exact Call].
Qed.
Theorem history s events out:Runs s events out->S.Valid V s->E.Holds V expected s->
 S.Valid V out /\ E.Holds V expected out /\ Forall(E.Released V expected)events.
Proof.
 intro Run;induction Run as[s|s event mid events out First Rest IH];intros Valid Good.
 - split;[exact Valid|split;[exact Good|constructor]].
 - destruct(one s event mid First Valid Good)as[MidValid[MidGood Event]].
   destruct(IH MidValid MidGood)as[Last[After All]];split;[exact Last|split;[exact After|constructor;assumption]].
Qed.
Theorem initialized events out:Runs(S.initial V)events out->
 S.Valid V out /\ E.Holds V expected out /\ Forall(E.Released V expected)events.
Proof. intro Run;apply(history _ _ _ Run(S.initialized V)(E.initial V expected)). Qed.
Theorem publication events out owner old packet:Runs(S.initial V)events out->
 In(P.Swapped owner old(R.Done V packet))events->packet=expected.
Proof.
 intros Run Member;pose proof(proj2(proj2(initialized events out Run)))as All.
 rewrite Forall_forall in All;specialize(All _ Member);cbn[E.Released]in All;injection All;intro Equal;exact Equal.
Qed.
Theorem reply events out reader packet:Runs(S.initial V)events out->
 P.threads(S.reference V out)reader=P.Returned(inl(R.Done V packet))->packet=expected.
Proof.
 intros Run Reply;destruct(SourceInstallReplyOrigin.initialized V packet events out reader(actual _ _ _ Run)Reply)as[owner[old Member]].
 eapply publication;[exact Run|exact Member].
Qed.
End Payload.
End SourceInstallComputedControl.
Print Assumptions SourceInstallComputedControl.reply.
