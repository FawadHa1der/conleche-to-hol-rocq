(** Indexed arbitrary interleavings of other record calls preserve every
    available record reference of the observing worker. Actual ticks of
    that worker are also allowed; an available caller cannot tick again. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallForeignAvailable SourceInstallPublicationArray SourceInstallPublicationControl
 SourceSchedulerQueueActorRecordReady ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallForeignArray.
Section Payload.
Context(V:Type).
Inductive Step(observer:nat):list(SourceInstallPublicationControl.State V)->SourceInstallPublicationArray.Event V->list(SourceInstallPublicationControl.State V)->Prop:=
 |indexed:forall refs key before event after,nth_error refs key=Some before->SourceInstallForeignAvailable.Step V observer before event after->
   Step observer refs(key,event)(ExportRoundsSet.set(SourceInstallPublicationControl.State V)refs key after).
Theorem actual observer refs event out:Step observer refs event out->SourceInstallPublicationArray.Step V refs event out.
Proof. intro Run;destruct Run;eapply SourceInstallPublicationArray.indexed;[exact H|eapply SourceInstallForeignAvailable.actual;exact H0]. Qed.
Theorem ready observer refs event out:Step observer refs event out->SourceSchedulerQueueActorRecordReady.ArrayReady V observer refs->SourceSchedulerQueueActorRecordReady.ArrayReady V observer out.
Proof.
 intros Run Before;destruct Run as[refs key old event next At One];intros other cell Lookup.
 destruct(Nat.eq_dec other key)as[Equal|Different].
 - subst other;rewrite(SourceInstallPublicationArray.same V refs key old next At)in Lookup;injection Lookup as Equal;subst cell.
   eapply SourceInstallForeignAvailable.available;[exact One|apply(Before key old);exact At].
 - rewrite SourceInstallPublicationArray.other in Lookup by exact Different;apply(Before other cell);exact Lookup.
Qed.
Inductive Runs(observer:nat):list(SourceInstallPublicationControl.State V)->list(SourceInstallPublicationArray.Event V)->list(SourceInstallPublicationControl.State V)->Prop:=
 |done:forall refs,Runs observer refs[]refs
 |more:forall refs event mid events out,Step observer refs event mid->Runs observer mid events out->Runs observer refs(event::events)out.
Theorem history observer refs events out:Runs observer refs events out->SourceSchedulerQueueActorRecordReady.ArrayReady V observer refs->
 SourceInstallPublicationArray.Runs V refs events out /\ SourceSchedulerQueueActorRecordReady.ArrayReady V observer out.
Proof.
 intro Run;induction Run;intro Before.
 - split;[constructor|exact Before].
 - destruct(IHRun(ready observer _ _ _ H Before))as[Trace After];split;[eapply SourceInstallPublicationArray.more;[eapply actual;exact H|exact Trace]|exact After].
Qed.
End Payload.
End SourceInstallForeignArray.
Print Assumptions SourceInstallForeignArray.history.
