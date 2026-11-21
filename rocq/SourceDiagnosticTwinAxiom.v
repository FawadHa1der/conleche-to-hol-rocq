(** The actual axiom arm either reports the same error or retains exactly
    the same ordered push history and successor cache at equal views. *)
From ConLeche Require Import Syntax SourceIndex SourceIndexTwin SourcePushedFrom SourceDiagnosticState SourceDiagnosticCore
 SourceDiagnosticAxiom SourceDiagnosticState SourceDiagnosticPointwise SourceDiagnosticRelRun CachedViewAxiomPins SourceDiagnosticViewDeclarations SourceDiagnosticTwinQuotient.
Unset Implicit Arguments.
Module SourceDiagnosticTwinAxiom.
Import SourceDiagnosticState SourceDiagnosticState.
Theorem tail a b cv:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(lift(SourceDiagnosticAxiom.tail a cv))(lift(SourceDiagnosticAxiom.tail b cv)).
Proof.
 intro Twin;unfold SourceDiagnosticAxiom.tail.
 rewrite(CachedViewAxiomPins.standard a b(SourceIndexTwin.find a b Twin)),
 (CachedViewAxiomPins.trust a b(SourceIndexTwin.find a b Twin)),
 (CachedViewAxiomPins.of_reduce a b(SourceIndexTwin.find a b Twin)).
 repeat match goal with|-context[if ?test then _ else _]=>destruct test end;
 first[apply SourceDiagnosticRelRun.pure,SourcePushedFrom.push|
 apply SourceDiagnosticRelRun.pure,SourcePushedFrom.reflexive|apply SourceDiagnosticRelRun.error].
Qed.
Theorem check p q a b cv:SourceDiagnosticPointwise.Calls p q->SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticAxiom.check p a cv)(SourceDiagnosticAxiom.check q b cv).
Proof.
 intros Calls Twin;unfold SourceDiagnosticAxiom.check;destruct(Name_eqb(cv_name cv)quotSoundName).
 - apply SourceDiagnosticTwinQuotient.sound.
 - apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro;apply tail;exact Twin].
Qed.
End SourceDiagnosticTwinAxiom.
Print Assumptions SourceDiagnosticTwinAxiom.check.
