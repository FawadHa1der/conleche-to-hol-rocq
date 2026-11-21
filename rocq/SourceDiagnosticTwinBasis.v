(** Actual basis installation pushes identical ordered deltas at twins,
    or rejects with the same error and exact cached state behavior. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexTwin SourcePushedFrom
 SourceDiagnosticState CachedDeclarationChecks CachedBasisStage SourceDiagnosticBasis SourceDiagnosticPointwise SourceDiagnosticRelRun.
Unset Implicit Arguments.
Module SourceDiagnosticTwinBasis.
Import BlockInstallation SourceDiagnosticState.
Theorem one a b ci:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBasis.one a ci)(SourceDiagnosticBasis.one b ci).
Proof.
 intro Twin;unfold SourceDiagnosticBasis.one;rewrite(SourceIndexTwin.find a b Twin).
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
 apply SourceDiagnosticRelRun.pure,SourcePushedFrom.push.
Qed.
Theorem many ds:forall a b,SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBasis.many a ds)(SourceDiagnosticBasis.many b ds).
Proof.
 induction ds as[|ci ds IH];intros a b Twin;[apply SourceDiagnosticRelRun.pure,SourcePushedFrom.reflexive|].
 cbn[SourceDiagnosticBasis.many];apply(SourceDiagnosticRelRun.bind _ _ (SourcePushedFrom.Pushed a b));[apply one;exact Twin|].
 intros x y Pushed;eapply SourceDiagnosticRelRun.weaken.
 - intros u v Delta;exact(SourcePushedFrom.transitive a b x y u v Pushed Delta).
 - apply IH;exact(SourcePushedFrom.twin a b x y Twin Pushed).
Qed.
Theorem prerequisite a b kind:SourceIndexTwin.Twin a b->CachedBasisStage.prerequisite a kind=CachedBasisStage.prerequisite b kind.
Proof. intro Twin;unfold CachedBasisStage.prerequisite;destruct kind;try reflexivity;rewrite(SourceIndexTwin.find a b Twin);reflexivity. Qed.
Theorem check a b kind:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBasis.check a kind)(SourceDiagnosticBasis.check b kind).
Proof.
 intro Twin;unfold SourceDiagnosticBasis.check;rewrite(prerequisite a b kind Twin).
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro];apply many;exact Twin.
Qed.
End SourceDiagnosticTwinBasis.
Print Assumptions SourceDiagnosticTwinBasis.check.
