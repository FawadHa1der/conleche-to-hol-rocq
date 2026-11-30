(** A completed packet in initialized publication control originates in
    an actual set(done) release event. Reads and tryTake cannot fabricate
    a packet; they only retain an existing completed value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory SourceInstallClaimHistory
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefValueUnique.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallDoneOrigin.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceInstallClaimHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Definition Produced packet(events:list(P.Event(R.RecordState V)bool)):=exists who old,In(P.Swapped who old(R.Done V packet))events.
Theorem observed packet value events out:H.Observations(R.RecordState V)bool value events out->
 Forall(C.AllowedEvent V)events->out=R.Done V packet->value=R.Done V packet \/ Produced packet events.
Proof.
 intro Trace;induction Trace as[value|value event mid events out Seen Rest IH];intros All Done.
 - left;exact Done.
 - inversion All as[|ev tail Allowed Following];subst ev tail.
   destruct(IH Following Done)as[Middle|[who[old Member]]].
   2:{right;exists who,old;right;exact Member. }
   destruct event as[|who read|who old answer next|who old next];cbn[P.Observe C.AllowedEvent]in Seen,Allowed.
   + left;rewrite<-Seen;exact Middle.
   + left;destruct Seen as[Read Equal];rewrite<-Equal;exact Middle.
   + left;destruct Seen as[Old Next];subst old mid;destruct value;cbn[R.take]in Allowed;
     injection Allowed as Answer New;subst answer next;try discriminate;exact Middle.
   + right;destruct Seen as[Old Next];subst mid;rewrite Middle;exists who,old;left;reflexivity.
Qed.
Theorem initialized packet events out:S.Runs V(S.initial V)events out->
 P.Good(R.Done V packet)(S.reference V out)->Produced packet events.
Proof.
 intros Run Good.
 destruct(SourceInstallPublicationHistory.preserved V _ events out Run(S.initialized V))as[Valid[Control Length]].
 destruct(C.history V _ events _ Control ltac:(intro;exact I))as[Trace[Safe Allowed]].
 destruct(H.initialized(R.RecordState V)bool(R.Free V)events _ Trace)as[value[Seen Last]].
 pose proof(SourceTypedRefValueUnique.unique(R.RecordState V)bool(S.reference V out)value(R.Done V packet)Last Good)as Done.
 destruct(observed packet(R.Free V)events value Seen Allowed Done)as[Impossible|Origin];[discriminate|exact Origin].
Qed.
End Payload.
End SourceInstallDoneOrigin.
Print Assumptions SourceInstallDoneOrigin.initialized.
