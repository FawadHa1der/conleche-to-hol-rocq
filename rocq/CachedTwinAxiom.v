(** The actual axiom arm either reports the same error or retains exactly
    the same ordered push history and successor cache at equal views. *)
From ConLeche Require Import Syntax SourceIndex SourceIndexTwin SourcePushedFrom CachedState CachedCoreCalls
 CachedAxiomStage CachedDeclarationChecks CachedPointwise CachedRelRun CachedViewAxiomPins CachedViewDeclarations CachedTwinQuotient.
Unset Implicit Arguments.
Module CachedTwinAxiom.
Import CachedState CachedDeclarationChecks.
Theorem tail a b cv:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(lift(CachedAxiomStage.tail a cv))(lift(CachedAxiomStage.tail b cv)).
Proof.
 intro Twin;unfold CachedAxiomStage.tail.
 rewrite(CachedViewAxiomPins.standard a b(SourceIndexTwin.find a b Twin)),
 (CachedViewAxiomPins.trust a b(SourceIndexTwin.find a b Twin)),
 (CachedViewAxiomPins.of_reduce a b(SourceIndexTwin.find a b Twin)).
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 first[apply CachedRelRun.pure,SourcePushedFrom.push|
 apply CachedRelRun.pure,SourcePushedFrom.reflexive|apply CachedRelRun.error].
Qed.
Theorem check p q a b cv:CachedPointwise.Calls p q->SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedAxiomStage.check p a cv)(CachedAxiomStage.check q b cv).
Proof.
 intros Calls Twin;unfold CachedAxiomStage.check;destruct(Name_eqb(cv_name cv)quotSoundName).
 - apply CachedTwinQuotient.sound.
 - apply CachedRelRun.bind_same;[apply CachedViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro;apply tail;exact Twin].
Qed.
End CachedTwinAxiom.
Print Assumptions CachedTwinAxiom.check.
