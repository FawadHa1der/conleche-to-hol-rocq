(** A packet observed as an old value of any actual read/modify/swap
    must already have been published. In initialized record control,
    even a retained read reply cannot invent a completed packet. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory SourceInstallClaimHistory
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceInstallDoneOrigin.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallReadOrigin.
Module S:=SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceInstallClaimHistory.
Module R:=SourceInstallRecordState.
Section Payload.
Context(V:Type).
Definition Consumed packet(event:P.Event(R.RecordState V)bool):=match event with
 |P.Silent=>False|P.Read _ value|P.Modify _ value _ _|P.Swapped _ value _=>value=R.Done V packet end.
Definition Seen packet events:=exists event,In event events /\ Consumed packet event.
Lemma value packet before event after:P.Observe before event after->Consumed packet event->before=R.Done V packet.
Proof. destruct event;cbn[P.Observe Consumed];intros Observe Read;try contradiction;destruct Observe;congruence. Qed.
Theorem observed packet before events after:H.Observations(R.RecordState V)bool before events after->
 Forall(C.AllowedEvent V)events->Seen packet events->before=R.Done V packet \/ SourceInstallDoneOrigin.Produced V packet events.
Proof.
 intro Trace;induction Trace as[before|before event mid events after One Rest IH];intros All[event0[Member Consumed0]].
 - contradiction.
 - inversion All as[|ev tail Allowed Following];subst ev tail;destruct Member as[Equal|Member].
   + subst event0;left;eapply value;[exact One|exact Consumed0].
   + destruct(IH Following ltac:(exists event0;split;assumption))as[Middle|[who[old Origin]]].
     * assert(Single:H.Observations(R.RecordState V)bool before[event]mid)by(eapply H.observations_more;[exact One|constructor]).
       destruct(SourceInstallDoneOrigin.observed V packet before[event]mid Single ltac:(constructor;[exact Allowed|constructor])Middle)as[Before|[who[old Origin]]].
       -- left;exact Before.
       -- right;exists who,old;destruct Origin as[Equal|Impossible];[left;exact Equal|contradiction].
     * right;exists who,old;right;exact Origin.
Qed.
Theorem initialized packet events out:S.Runs V(S.initial V)events out->Seen packet events->SourceInstallDoneOrigin.Produced V packet events.
Proof.
 intros Run Read;destruct(SourceInstallPublicationHistory.preserved V _ events out Run(S.initialized V))as[Valid[Control Length]].
 destruct(C.history V _ events _ Control ltac:(intro;exact I))as[Trace[Safe Allowed]].
 destruct(H.initialized(R.RecordState V)bool(R.Free V)events _ Trace)as[last[Observed Good]].
 destruct(observed packet(R.Free V)events last Observed Allowed Read)as[Impossible|Origin];[discriminate|exact Origin].
Qed.
End Payload.
End SourceInstallReadOrigin.
Print Assumptions SourceInstallReadOrigin.initialized.
