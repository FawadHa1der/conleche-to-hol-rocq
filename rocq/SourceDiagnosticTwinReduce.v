(** The immediate opaque reduce* arm commutes with actual equal views:
    same error, or the same single constant push and successor cache. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndexTwin SourceTwinOverlay SourcePushedFrom SourceDiagnosticState
 SourceDiagnosticReduce SourceDiagnosticPointwise SourceDiagnosticRelRun SourceDiagnosticViewDeclarations SourceDiagnosticViewReduceCertificate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticTwinReduce.
Theorem check p q a b cv value:SourceDiagnosticPointwise.Calls p q->SourceIndexTwin.Twin a b->
 SourceDiagnosticRelRun.Rel(SourcePushedFrom.Pushed a b)(SourceDiagnosticReduce.check p a cv value)(SourceDiagnosticReduce.check q b cv value).
Proof.
 intros Calls Twin;unfold SourceDiagnosticReduce.check.
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewDeclarations.constant;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticPointwise.reflexive|intro].
 apply SourceDiagnosticRelRun.bind_same;[apply SourceDiagnosticViewDeclarations.value;[exact Calls|exact(SourceIndexTwin.find a b Twin)]|intro].
 apply SourceDiagnosticRelRun.bind_same.
 - apply SourceDiagnosticViewReduceCertificate.check;[exact Calls|exact(SourceIndexTwin.find a b Twin)|apply SourceTwinOverlay.read;exact Twin].
 - intro;apply SourceDiagnosticRelRun.pure,SourcePushedFrom.push.
Qed.
End SourceDiagnosticTwinReduce.
Print Assumptions SourceDiagnosticTwinReduce.check.
