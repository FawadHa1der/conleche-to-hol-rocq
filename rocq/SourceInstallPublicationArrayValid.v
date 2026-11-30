(** Record-control validity is derived for every slot from the actual
    initialized array history, including arbitrary record interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationArray SourceInstallPublicationControl SourceInstallPublicationPreservation ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationArrayValid.
Module A:=SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Module U:=ExportRoundsSet.
Section Payload.
Context(V:Type).
Lemma lookup refs:Forall(S.Valid V)refs->forall key cell,nth_error refs key=Some cell->S.Valid V cell.
Proof.
 intro All;induction All;intros[|key]cell At;cbn[nth_error]in At;try discriminate.
 - injection At as Equal;subst cell;exact H.
 - eapply IHAll;exact At.
Qed.
Lemma updated refs:Forall(S.Valid V)refs->forall key cell,S.Valid V cell->Forall(S.Valid V)(U.set(S.State V)refs key cell).
Proof. intro All;induction All;intros[|key]cell Good;cbn[U.set];constructor;assumption||apply IHAll;assumption. Qed.
Theorem one refs event out:A.Step V refs event out->Forall(S.Valid V)refs->Forall(S.Valid V)out.
Proof.
 intros Step Before;destruct Step as[refs key old event next At Actual];apply updated;[exact Before|].
 eapply SourceInstallPublicationPreservation.step;[eapply lookup;[exact Before|exact At]|exact Actual].
Qed.
Theorem history refs events out:A.Runs V refs events out->Forall(S.Valid V)refs->Forall(S.Valid V)out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initial n:Forall(S.Valid V)(A.initial V n).
Proof. induction n;cbn[A.initial repeat];constructor;[apply S.initialized|exact IHn]. Qed.
Theorem selected n events out key cell:A.Runs V(A.initial V n)events out->nth_error out key=Some cell->S.Valid V cell.
Proof. intros Run At;eapply lookup;[eapply history;[exact Run|apply initial]|exact At]. Qed.
End Payload.
End SourceInstallPublicationArrayValid.
Print Assumptions SourceInstallPublicationArrayValid.selected.
