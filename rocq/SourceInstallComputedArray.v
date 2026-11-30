(** Arbitrarily interleaved actual record operations preserve the packet
    assigned to each index. Publication invocations must come from the
    corresponding computed-control step; the source computation bridge
    discharges that obligation separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallComputedControl SourceInstallExpectedPacket
 SourceInstallPublicationArray SourceInstallPublicationControl SourceInstallArrayPacketOrigin
 SourceInstallRecordState SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallComputedArray.
Module C:=SourceInstallComputedControl.
Module E:=SourceInstallExpectedPacket.
Module A:=SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module R:=SourceInstallRecordState.
Module U:=ExportRoundsSet.
Section Payload.
Context(V:Type)(expected:nat->V).
Definition Holds refs:=forall key cell,nth_error refs key=Some cell->
 S.Valid V cell /\ E.Holds V(expected key)cell.
Definition Released(event:A.Event V):=E.Released V(expected(fst event))(snd event).
Inductive Step:list(S.State V)->A.Event V->list(S.State V)->Prop:=
 |indexed:forall refs key before event after,nth_error refs key=Some before->
 C.Step V(expected key)before event after->Step refs(key,event)(U.set(S.State V)refs key after).
Inductive Runs:list(S.State V)->list(A.Event V)->list(S.State V)->Prop:=
 |done:forall refs,Runs refs[]refs
 |more:forall refs event mid events out,Step refs event mid->Runs mid events out->Runs refs(event::events)out.
Theorem actual_step refs event out:Step refs event out->A.Step V refs event out.
Proof.
 intro Run;destruct Run as[refs key before event after At Call].
 eapply A.indexed;[exact At|exact(C.actual_step V(expected key)before event after Call)].
Qed.
Theorem actual refs events out:Runs refs events out->A.Runs V refs events out.
Proof.
 intro Run;induction Run as[refs|refs event mid events out First Rest IH].
 - apply A.done.
 - eapply A.more;[apply actual_step;exact First|exact IH].
Qed.
Theorem initial n:Holds(A.initial V n).
Proof. intros key cell At;apply nth_error_In in At;apply repeat_spec in At;subst cell;split;[apply S.initialized|apply E.initial]. Qed.
Theorem one refs event out:Step refs event out->Holds refs->Holds out /\ Released event.
Proof.
 intros Run Before;destruct Run as[refs key cell event after At Call].
 destruct(Before key cell At)as[Valid Good].
 destruct(C.one V(expected key)cell event after Call Valid Good)as[NextValid[NextGood Event]].
 split;[|exact Event];intros index value Lookup;destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite(A.same V refs key cell after At)in Lookup;injection Lookup as Equal;subst value;split;assumption.
 - rewrite A.other in Lookup by exact Different;exact(Before index value Lookup).
Qed.
Theorem history refs events out:Runs refs events out->Holds refs->Holds out /\ Forall Released events.
Proof.
 intro Run;induction Run as[refs|refs event mid events out First Rest IH];intro Before.
 - split;[exact Before|constructor].
 - destruct(one refs event mid First Before)as[Mid Event];destruct(IH Mid)as[Last All].
   split;[exact Last|constructor;assumption].
Qed.
Theorem initialized n events out:Runs(A.initial V n)events out->Holds out /\ Forall Released events.
Proof. intro Run;exact(history _ _ _ Run(initial n)). Qed.
Theorem publication n events out key owner old packet:Runs(A.initial V n)events out->
 In(key,P.Swapped owner old(R.Done V packet))events->packet=expected key.
Proof.
 intros Run Member;pose proof(proj2(initialized n events out Run))as All;rewrite Forall_forall in All.
 specialize(All _ Member);cbn[Released E.Released]in All;injection All;intro Equal;exact Equal.
Qed.
Theorem completed n events out key cell packet:Runs(A.initial V n)events out->nth_error out key=Some cell->
 P.Good(R.Done V packet)(S.reference V cell)->packet=expected key.
Proof.
 intros Run At Good;destruct(SourceInstallArrayPacketOrigin.completed V n events out key cell packet(actual _ _ _ Run)At Good)as[owner[old Member]].
 eapply publication;[exact Run|exact Member].
Qed.
Theorem replied n events out key cell packet observer:Runs(A.initial V n)events out->nth_error out key=Some cell->
 P.threads(S.reference V cell)observer=P.Returned(inl(R.Done V packet))->packet=expected key.
Proof.
 intros Run At Reply;destruct(SourceInstallArrayPacketOrigin.replied V n events out key cell packet observer(actual _ _ _ Run)At Reply)as[owner[old Member]].
 eapply publication;[exact Run|exact Member].
Qed.
End Payload.
End SourceInstallComputedArray.
Print Assumptions SourceInstallComputedArray.completed.
Print Assumptions SourceInstallComputedArray.replied.
