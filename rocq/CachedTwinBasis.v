(** Actual basis installation pushes identical ordered deltas at twins,
    or rejects with the same error and exact cached state behavior. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexTwin SourcePushedFrom
 CachedState CachedDeclarationChecks CachedBasisStage CachedPointwise CachedRelRun.
Unset Implicit Arguments.
Module CachedTwinBasis.
Import BlockInstallation CachedState.
Theorem one a b ci:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedBasisStage.one a ci)(CachedBasisStage.one b ci).
Proof.
 intro Twin;unfold CachedBasisStage.one;rewrite(SourceIndexTwin.find a b Twin).
 apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro].
 apply CachedRelRun.pure,SourcePushedFrom.push.
Qed.
Theorem many ds:forall a b,SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedBasisStage.many a ds)(CachedBasisStage.many b ds).
Proof.
 induction ds as[|ci ds IH];intros a b Twin;[apply CachedRelRun.pure,SourcePushedFrom.reflexive|].
 cbn[CachedBasisStage.many];apply(CachedRelRun.bind _ _ (SourcePushedFrom.Pushed a b));[apply one;exact Twin|].
 intros x y Pushed;eapply CachedRelRun.weaken.
 - intros u v Delta;exact(SourcePushedFrom.transitive a b x y u v Pushed Delta).
 - apply IH;exact(SourcePushedFrom.twin a b x y Twin Pushed).
Qed.
Theorem prerequisite a b kind:SourceIndexTwin.Twin a b->CachedBasisStage.prerequisite a kind=CachedBasisStage.prerequisite b kind.
Proof. intro Twin;unfold CachedBasisStage.prerequisite;destruct kind;try reflexivity;rewrite(SourceIndexTwin.find a b Twin);reflexivity. Qed.
Theorem check a b kind:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedBasisStage.check a kind)(CachedBasisStage.check b kind).
Proof.
 intro Twin;unfold CachedBasisStage.check;rewrite(prerequisite a b kind Twin).
 apply CachedRelRun.bind_same;[apply CachedPointwise.reflexive|intro];apply many;exact Twin.
Qed.
End CachedTwinBasis.
Print Assumptions CachedTwinBasis.check.
