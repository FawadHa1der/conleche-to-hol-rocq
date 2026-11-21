(** Projection reduction uses equal table selection, actual constructor
    certification and the same cached literal normalization. *)
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceDiagnosticState SourceDiagnosticCore CachedProjectionReduction SourceDiagnosticHeadReduction
 SourceDiagnosticPointwise CachedViewProjection SourceDiagnosticViewLiteralReduction.
Unset Implicit Arguments.
Module SourceDiagnosticViewProjectionReduction.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Lemma certificate c args:CachedProjectionReduction.projCertF a c args=CachedProjectionReduction.projCertF b c args.
Proof. unfold CachedProjectionReduction.projCertF;rewrite Read;reflexivity. Qed.
Lemma at_certificate verified c args:CachedProjectionReduction.projCertAtF a verified c args=CachedProjectionReduction.projCertAtF b verified c args.
Proof. unfold CachedProjectionReduction.projCertAtF;rewrite certificate;reflexivity. Qed.
Theorem select mode sn i c:CachedProjectionReduction.select mode a sn i c=CachedProjectionReduction.select mode b sn i c.
Proof.
 unfold CachedProjectionReduction.select;rewrite(CachedViewProjection.project a b Table).
 destruct(SourceIndex.findProj b sn i);[|reflexivity];destruct(getAppFn c);try reflexivity.
 rewrite at_certificate;reflexivity.
Qed.
Theorem reduce mode d sn i c:
 Same(SourceDiagnosticHeadReduction.reduceProjCoreI mode p a d sn i c)(SourceDiagnosticHeadReduction.reduceProjCoreI mode q b d sn i c).
Proof.
 unfold SourceDiagnosticHeadReduction.reduceProjCoreI;apply bind_same.
 - apply SourceDiagnosticViewLiteralReduction.projection;assumption.
 - intro c';rewrite select;apply reflexive.
Qed.
End Reads.
End SourceDiagnosticViewProjectionReduction.
Print Assumptions SourceDiagnosticViewProjectionReduction.reduce.
