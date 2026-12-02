(** A completed record and a retained done reply both imply availability
    of their own promise. This follows the actual publishing worker through
    its pending swap and release, including interleaving at other indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseFineHistory SourcePromiseConcurrentWorkerAvailable
 SourceDeferredPromiseLookup SourceInstallPacketPredicate SourceInstallPublicationArray SourceInstallPublicationControl
 SourceInstallPublicationPreservation SourceInstallArrayPacketOrigin SourceInstallRecordState SourceTypedRefProtocol
 SourceTypedRefHistory ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineAvailableHistory.
Module F:=SourcePromiseFineHistory.
Module D:=SourceDeferredPromiseLookup.
Module E:=SourceInstallPacketPredicate.
Module S:=SourceInstallPublicationControl.
Module A:=SourceInstallPublicationArray.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(final:list(SourcePromiseProtocol.SourcePromiseProtocol.State D.Slot)).
Definition Packet:=SourceDiagnosticInstallPacket.SourceDiagnosticInstallPacket.Packet.
Definition Available key:=exists answer,D.slot final key=Some answer.
Definition Property key (_:Packet):=Available key.
Definition Holds refs:=forall key cell,nth_error refs key=Some cell->S.Valid Packet cell /\ E.Holds Packet(Property key)cell.
Definition Released(event:A.Event Packet):=E.Released Packet(Property(fst event))(snd event).
Theorem call_actual key cell event out:F.Call mode fuel pins ds hash parts final key cell event out->S.Step Packet cell event out.
Proof. intro Run;destruct Run;[eapply S.read|eapply S.claim|eapply S.write|eapply S.tick];eassumption. Qed.
Theorem actual refs events out:F.Runs mode fuel pins ds hash parts final refs events out->A.Runs Packet refs events out.
Proof.
 intro Run;induction Run as[refs|refs event mid events out First Rest IH].
 - constructor.
 - eapply A.more;[|exact IH];destruct First as[refs key before event after At Call].
   eapply A.indexed;[exact At|eapply call_actual;exact Call].
Qed.
Theorem call key cell event out:length final=length ds->
 F.Call mode fuel pins ds hash parts final key cell event out->S.Valid Packet cell->E.Holds Packet(Property key)cell->
 S.Valid Packet out /\ E.Holds Packet(Property key)out /\ E.Released Packet(Property key)event.
Proof.
 intros Size Run Valid Good;split;[eapply SourceInstallPublicationPreservation.step;[exact Valid|eapply call_actual;exact Run]|].
 destruct Run as[cell owner out Get|cell owner out Take|cell owner packet out Executed Publish|cell owner out event Tick].
 - change(S.get Packet owner cell=Some out)in Get;unfold S.get in Get;destruct(H.invoke(R.RecordState Packet)bool owner H.Get(S.reference Packet cell))as[raw|]eqn:Call;[|discriminate].
   injection Get as Out;subst out;split;[eapply E.ordinary with(op:=H.Get);[exact Good|intros;discriminate|exact Call]|exact I].
 - change(S.take Packet owner cell=Some out)in Take;unfold S.take in Take;destruct(H.invoke(R.RecordState Packet)bool owner(H.ModifyGet(R.take Packet))(S.reference Packet cell))as[raw|]eqn:Call;[|discriminate].
   injection Take as Out;subst out;split;[eapply E.ordinary with(op:=H.ModifyGet(R.take Packet));[exact Good|intros;discriminate|exact Call]|exact I].
 - split;[|exact I];eapply E.published;[exact Good| |exact Publish].
   destruct Executed as[states[checked[Worker Later]]].
   exact(SourcePromiseConcurrentWorkerAvailable.own mode fuel pins ds hash parts states owner key checked packet final Worker Later Size).
 - change(S.advance Packet owner cell=Some(out,event))in Tick;unfold S.advance in Tick;destruct(P.tick owner(S.reference Packet cell))as[[raw ev]|]eqn:Call;[|discriminate].
   injection Tick as Out Event;subst out event;destruct Valid as[value[Stored[Safe Rest]]].
   eapply E.advanced;[exact Good|exact Safe|exact Call].
Qed.
Theorem initial n:Holds(A.initial Packet n).
Proof. intros key cell At;apply nth_error_In in At;apply repeat_spec in At;subst cell;split;[apply S.initialized|apply E.initial]. Qed.
Theorem one refs event out:length final=length ds->F.Step mode fuel pins ds hash parts final refs event out->Holds refs->Holds out /\ Released event.
Proof.
 intros Size Run Before;destruct Run as[refs key cell event after At Call].
 destruct(Before key cell At)as[Valid Good].
 destruct(call key cell event after Size Call Valid Good)as[NextValid[NextGood Event]].
 split;[|exact Event];intros index value Lookup;change(nth_error(ExportRoundsSet.set(S.State Packet)refs key after)index=Some value)in Lookup;destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite(A.same Packet refs key cell after At)in Lookup;injection Lookup as Equal;subst value;split;assumption.
 - rewrite A.other in Lookup by exact Different;exact(Before index value Lookup).
Qed.
Theorem history refs events out:length final=length ds->F.Runs mode fuel pins ds hash parts final refs events out->Holds refs->Holds out /\ Forall Released events.
Proof.
 intros Size Run;induction Run as[refs|refs event mid events out First Rest IH];intro Before.
 - split;[exact Before|constructor].
 - destruct(one refs event mid Size First Before)as[Mid Event];destruct(IH Mid)as[Last All].
   split;[exact Last|constructor;assumption].
Qed.
Theorem publication n events out key owner old packet:length final=length ds->
 F.Runs mode fuel pins ds hash parts final(A.initial Packet n)events out->
 In(key,P.Swapped owner old(R.Done Packet packet))events->Available key.
Proof.
 intros Size Run Member;pose proof(proj2(history _ _ _ Size Run(initial n)))as All;rewrite Forall_forall in All.
 specialize(All _ Member);exact(All packet eq_refl).
Qed.
Theorem completed n events out key cell packet:length final=length ds->
 F.Runs mode fuel pins ds hash parts final(A.initial Packet n)events out->nth_error out key=Some cell->
 P.Good(R.Done Packet packet)(S.reference Packet cell)->Available key.
Proof.
 intros Size Run At Good;destruct(SourceInstallArrayPacketOrigin.completed Packet n events out key cell packet(actual _ _ _ Run)At Good)as[owner[old Member]].
 eapply publication;[exact Size|exact Run|exact Member].
Qed.
Theorem replied n events out key cell packet observer:length final=length ds->
 F.Runs mode fuel pins ds hash parts final(A.initial Packet n)events out->nth_error out key=Some cell->
 P.threads(S.reference Packet cell)observer=P.Returned(inl(R.Done Packet packet))->Available key.
Proof.
 intros Size Run At Reply;destruct(SourceInstallArrayPacketOrigin.replied Packet n events out key cell packet observer(actual _ _ _ Run)At Reply)as[owner[old Member]].
 eapply publication;[exact Size|exact Run|exact Member].
Qed.
End Program.
End SourcePromiseFineAvailableHistory.
Print Assumptions SourcePromiseFineAvailableHistory.completed.
Print Assumptions SourcePromiseFineAvailableHistory.replied.
