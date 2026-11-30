(** A successful actual claim can only start from an unclaimed ticket.
    The proof uses the monotone nonfree record value through all allowed
    reference interleavings, rather than assuming a fresh record state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory
 SourceInstallClaimHistory SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallClaimOrigin.
Section Payload.
Context(A:Type).
Lemma claims_app first second:SourceInstallClaimHistory.claims A(first++second)=SourceInstallClaimHistory.claims A first+SourceInstallClaimHistory.claims A second.
Proof. induction first;cbn[app SourceInstallClaimHistory.claims];[reflexivity|rewrite IHfirst;lia]. Qed.
Theorem successful s prefix out who old next:
 SourceInstallPublicationControl.Valid A s->
 SourceInstallPublicationControl.Runs A s(prefix++[SourceTypedRefProtocol.Modify who old true next])out->
 SourceInstallPublicationControl.ticket A s=SourceInstallPublicationControl.Unclaimed.
Proof.
 intros Before Run.
 assert(Impossible:SourceInstallPublicationControl.ticket A s<>SourceInstallPublicationControl.Unclaimed->False).
 { intro Different;pose proof Before as Valid;destruct Valid as(value & Good & Safe & Nonfree & Aligned & Ledger).
   destruct(SourceInstallPublicationHistory.preserved A _ _ _ Run Before)as(After & ClaimTrace & Completed).
   destruct(SourceInstallClaimHistory.history A _ _ _ ClaimTrace Safe)as(Actual & OutSafe & Allowed).
   destruct(SourceTypedRefHistory.trace(SourceInstallRecordState.RecordState A)bool value _ _ _ Actual Good)as(last & Observed & Last).
   assert(Budget:SourceInstallClaimHistory.Budget A value 1).
   { split;[lia|intro;apply Nonfree;exact Different]. }
   pose proof(SourceInstallClaimHistory.observed A _ _ _ Observed Allowed 1 Budget)as FinalBudget.
   unfold SourceInstallClaimHistory.Budget in FinalBudget;rewrite claims_app in FinalBudget.
   cbn[SourceInstallClaimHistory.claims SourceInstallClaimHistory.claim]in FinalBudget;lia. }
 destruct(SourceInstallPublicationControl.ticket A s);[reflexivity|exfalso;apply Impossible;discriminate|exfalso;apply Impossible;discriminate|exfalso;apply Impossible;discriminate].
Qed.
End Payload.
End SourceInstallClaimOrigin.
Print Assumptions SourceInstallClaimOrigin.successful.
