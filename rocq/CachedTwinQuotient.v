(** Actual parsed quotient installation preserves shared push histories,
    including the entire QType basis and the identity/soundness arms. *)
From ConLeche Require Import Syntax SourceIndexTwin SourcePushedFrom CachedState CachedQuotientStage CachedRelRun CachedTwinBasis.
Unset Implicit Arguments.
Module CachedTwinQuotient.
Theorem check a b k cv:SourceIndexTwin.Twin a b->
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedQuotientStage.check a k cv)(CachedQuotientStage.check b k cv).
Proof.
 intro Twin;unfold CachedQuotientStage.check;destruct(SourcePins.SourcePins.quotPinHit k cv).
 - destruct k;try(apply CachedRelRun.pure,SourcePushedFrom.reflexive);apply CachedTwinBasis.check;exact Twin.
 - apply CachedRelRun.error.
Qed.
Theorem sound a b cv:
 CachedRelRun.Rel(SourcePushedFrom.Pushed a b)(CachedQuotientStage.sound a cv)(CachedQuotientStage.sound b cv).
Proof.
 unfold CachedQuotientStage.sound;destruct(SourceCanon.SourceCanon.infoEqFast(CIAxiom cv)BasisSyntax.BasisSyntax.quotSoundRaw);
 [apply CachedRelRun.pure,SourcePushedFrom.reflexive|apply CachedRelRun.error].
Qed.
End CachedTwinQuotient.
Print Assumptions CachedTwinQuotient.check.
Print Assumptions CachedTwinQuotient.sound.
