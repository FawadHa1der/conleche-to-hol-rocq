(** Full immediate native definition installation at twins, including
    structural and WF certificates, overlays, all failures and the push. *)
From ConLeche Require Import Syntax SourceIndexTwin SourceTwinOverlay SourcePushedFrom SourceDiagnosticState
 SourceDiagnosticNat SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewDeclarations
 SourceDiagnosticViewNatEquations SourceDiagnosticViewWfChecks.
Unset Implicit Arguments.
Module SourceDiagnosticTwinNatDefinition.
Theorem check p q pins a b cv value hint:SourceDiagnosticPointwise.Calls p q->SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)
 (SourceDiagnosticNat.check p pins a cv value hint)(SourceDiagnosticNat.check q pins b cv value hint).
Proof.
 intros Calls Twin;unfold SourceDiagnosticNat.check.
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewDeclarations.value;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply SourceDiagnosticRelRun.bind_same.
 - apply SourceDiagnosticViewNatEquations.structural;[exact Calls|apply SourceTwinOverlay.read;exact Twin].
 - intro;apply SourceDiagnosticRelRun.bind_same.
   + destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[|apply SourceDiagnosticPointwise.reflexive].
     apply SourceDiagnosticViewWfChecks.check;[exact Calls|exact(SourceIndexTwin.find a b Twin)|apply SourceTwinOverlay.read;exact Twin].
   + intro;apply SourceDiagnosticRelRun.pure,SourcePushedFrom.push.
Qed.
End SourceDiagnosticTwinNatDefinition.
Print Assumptions SourceDiagnosticTwinNatDefinition.check.
