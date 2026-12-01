(** A true tryTake answer is the actual first transition from free.
    In a valid publication protocol its preceding ticket is therefore
    unclaimed, providing the entry point for the promise-freshness law. *)
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory
 SourceInstallClaimHistory SourceInstallRecordState SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceInstallClaimFresh.
Module R:=SourceInstallPublicationControl.
Module C:=SourceInstallClaimHistory.
Module V:=SourceInstallRecordState.
Module P:=SourceTypedRefProtocol.
Theorem origin A s owner old next out:R.Valid A s->
 R.Step A s(P.Modify owner old true next)out->R.ticket A s=R.Unclaimed.
Proof.
 intros[value[Good[Safe[Nonfree Other]]]]Actual.
 pose proof(SourceInstallPublicationHistory.step_projection A s _ out Actual)as Physical.
 inversion Physical;subst.
 assert(Allowed:C.AllowedEvent A(P.Modify owner old true next)).
 { eapply (proj2(C.tick_safe A _ _ _ _ Safe H)). }
 assert(Seen:exists last,P.Observe value(P.Modify owner old true next)last /\ P.Good last(R.reference A out)).
 { eapply P.refinement;[exact Good|exact H]. }
 destruct Seen as[last[Observed Last]];cbn[P.Observe]in Observed;destruct Observed as[Old Final];subst old.
 cbn[C.AllowedEvent]in Allowed;destruct value;cbn[V.take]in Allowed;try discriminate.
 destruct(R.ticket A s)eqn:Ticket;try reflexivity;exfalso;apply(Nonfree ltac:(congruence));reflexivity.
Qed.
End SourceInstallClaimFresh.
