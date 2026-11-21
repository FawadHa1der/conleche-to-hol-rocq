(** Actual parsed quotient installation preserves shared push histories,
    including the entire QType basis and the identity/soundness arms. *)
From ConLeche Require Import Syntax SourceIndexTwin SourcePushedFrom SourceDiagnosticState SourceDiagnosticBasis SourceDiagnosticRelRun SourceDiagnosticTwinBasis.
Unset Implicit Arguments.
Module SourceDiagnosticTwinQuotient.
Theorem check a b k cv:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBasis.quotient a k cv)(SourceDiagnosticBasis.quotient b k cv).
Proof.
 intro Twin;unfold SourceDiagnosticBasis.quotient;destruct(SourcePins.SourcePins.quotPinHit k cv).
 - destruct k;try(apply SourceDiagnosticRelRun.pure,SourcePushedFrom.reflexive);apply SourceDiagnosticTwinBasis.check;exact Twin.
 - apply SourceDiagnosticRelRun.error.
Qed.
Theorem sound a b cv:
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBasis.sound a cv)(SourceDiagnosticBasis.sound b cv).
Proof.
 unfold SourceDiagnosticBasis.sound;destruct(SourceCanon.SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.BasisSyntax.quotSoundRaw);
 [apply SourceDiagnosticRelRun.pure,SourcePushedFrom.reflexive|apply SourceDiagnosticRelRun.error].
Qed.
End SourceDiagnosticTwinQuotient.
Print Assumptions SourceDiagnosticTwinQuotient.check.
Print Assumptions SourceDiagnosticTwinQuotient.sound.
