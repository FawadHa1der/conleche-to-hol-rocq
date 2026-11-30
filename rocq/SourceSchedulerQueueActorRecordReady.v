(** The selected worker's record references are available initially and
    again after an actual completed indexed call. Record validity comes
    from the shared initialized history, not a fresh-reference premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallTakeProgress SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallPublicationArrayValid SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady SourceDependencyGraph SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorRecordReady.
Section Payload.
Context(V:Type).
Definition ArrayReady who refs:=forall key cell,nth_error refs key=Some cell->SourceInstallTakeProgress.Available V who cell.
Definition Ready who s:=ArrayReady who(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s)).
Theorem returned who refs out key cell reply:ArrayReady who refs->nth_error out key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V cell)who=SourceTypedRefProtocol.Returned reply->
 (forall other,other<>key->nth_error out other=nth_error refs other)->ArrayReady who out.
Proof.
 intros Before At Reply Others index value Lookup;destruct(Nat.eq_dec index key)as[Equal|Different].
 - subst index;rewrite At in Lookup;injection Lookup as Equal;subst value;right;exists reply;exact Reply.
 - eapply Before;rewrite<-Others by exact Different;exact Lookup.
Qed.
Theorem initial_array who n:ArrayReady who(SourceInstallPublicationArray.initial V n).
Proof.
 unfold ArrayReady;induction n;intros[|key]cell At;cbn[SourceInstallPublicationArray.initial repeat nth_error]in At;try discriminate.
 - injection At as Equal;subst cell;left;reflexivity.
 - eapply IHn;exact At.
Qed.
Theorem initialized hash base gate ds jobs programs who:Ready who(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs).
Proof.
 change(ArrayReady who(SourceInstallPublicationArray.initial V(length(SourceDependencyGraph.run hash base gate ds jobs))));apply initial_array.
Qed.
Theorem valid_at hash base gate ds jobs s key cell:SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 nth_error(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->SourceInstallPublicationControl.Valid V cell.
Proof.
 intros Valid At;pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 eapply SourceInstallPublicationArrayValid.selected;[exact(proj1(proj1 Global))|exact At].
Qed.
End Payload.
End SourceSchedulerQueueActorRecordReady.
Print Assumptions SourceSchedulerQueueActorRecordReady.initialized.
Print Assumptions SourceSchedulerQueueActorRecordReady.valid_at.
