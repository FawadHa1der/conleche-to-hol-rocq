(** End-to-end actual general inductive block installation congruence.
    No block-installer, core-call, positivity or generated-rule oracle. *)
From ConLeche Require Import Syntax SourceDiagnosticBlockTail SourceIndexTwin SourcePushedFrom CachedBlockTail
 SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticTwinBlockPass SourceDiagnosticTwinBlockTail.
Unset Implicit Arguments.
Module SourceDiagnosticTwinBlock.
Theorem check mode fuel a b block parts:SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticBlockTail.checkBlock mode fuel a block parts)
 (SourceDiagnosticBlockTail.checkBlock mode fuel b block parts).
Proof.
 intro Twin;unfold SourceDiagnosticBlockTail.checkBlock.
 do 2(apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro]).
 apply(SourceDiagnosticRelRun.bind _ _ (SourceDiagnosticTwinBlockPass.Related a b)).
 - apply SourceDiagnosticTwinBlockPass.check;exact Twin.
 - intros x y Pass;apply SourceDiagnosticTwinBlockTail.check;assumption.
Qed.
End SourceDiagnosticTwinBlock.
Print Assumptions SourceDiagnosticTwinBlock.check.
