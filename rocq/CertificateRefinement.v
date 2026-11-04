(** Refinement of the source proof/eta/structure equality certificates. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreCertificates
  ResultRefinement IotaRefinement MajorRefinement.
Unset Implicit Arguments.
Module CertificateRefinement.
Import BlockInstallation CoreReduction ResultRefinement.
Section Refine.
Variables p q:Calls.
Hypothesis calls:CallsRefine p q.
Theorem proof_irrelevance:forall env d a b,
  Refines(CoreCertificates.proofIrrel p env d a b)(CoreCertificates.proofIrrel q env d a b).
Proof. intros;apply MajorRefinement.proof_irrelevance;apply MajorRefinement.major_calls;exact calls. Qed.
#[local] Hint Resolve proof_irrelevance:refinement.
Theorem proposition_irrelevance:forall env d a b,
  Refines(CoreCertificates.propIrrel p env d a b)(CoreCertificates.propIrrel q env d a b).
Proof. intros;unfold CoreCertificates.propIrrel;steps. Qed.
Theorem equality_list:forall env d xs ys,
  Refines(CoreCertificates.defEqList p env d xs ys)(CoreCertificates.defEqList q env d xs ys).
Proof. intros;apply IotaRefinement.list_equality;apply checker_refines;exact calls. Qed.
#[local] Hint Resolve equality_list:refinement.
Theorem structure_with:forall env d a b wt,
  Refines(CoreCertificates.structEtaCertWith p env d a b wt)(CoreCertificates.structEtaCertWith q env d a b wt).
Proof. intros;unfold CoreCertificates.structEtaCertWith;steps. Qed.
#[local] Hint Resolve structure_with:refinement.
Theorem structure_eta:forall env d a b,
  Refines(CoreCertificates.structEtaCert p env d a b)(CoreCertificates.structEtaCert q env d a b).
Proof. intros;unfold CoreCertificates.structEtaCert;steps. Qed.
Theorem structure_unit:forall env d a b,
  Refines(CoreCertificates.structUnitCert p env d a b)(CoreCertificates.structUnitCert q env d a b).
Proof. intros;unfold CoreCertificates.structUnitCert;steps. Qed.
#[local] Hint Resolve proposition_irrelevance structure_eta structure_unit:refinement.
Theorem eta:forall mode env d A B e,
  Refines(CoreCertificates.etaCert mode p env d A B e)(CoreCertificates.etaCert mode q env d A B e).
Proof. intros;unfold CoreCertificates.etaCert;steps. Qed.
Theorem stuck:forall env d a b,
  Refines(CoreCertificates.stuckIrrel p env d a b)(CoreCertificates.stuckIrrel q env d a b).
Proof. intros;unfold CoreCertificates.stuckIrrel;steps. Qed.
End Refine.
End CertificateRefinement.
Print Assumptions CertificateRefinement.eta.
Print Assumptions CertificateRefinement.stuck.
