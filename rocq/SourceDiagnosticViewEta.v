(** Exact lambda eta certificate with its verified-only body type checks. *)
From ConLeche Require Import Syntax SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticStructures
 SourceDiagnosticPointwise SourceDiagnosticViewMajorBranches.
Unset Implicit Arguments.
Module SourceDiagnosticViewEta.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem body mode d term cod A y:Same(SourceDiagnosticStructures.lambdaBody mode p d term cod A y)(SourceDiagnosticStructures.lambdaBody mode q d term cod A y).
Proof.
 unfold SourceDiagnosticStructures.lambdaBody;apply bind_same;[apply reflexive|intro x].
 apply bind_same;[apply(equal p q Calls)|intros[]];[|apply reflexive].
 destruct(verifiedChecks mode);[|apply reflexive].
 apply bind_same;[apply(infer p q Calls)|intro t1].
 apply bind_same;[apply reflexive|intro t2;apply(equal p q Calls)].
Qed.
Theorem with_type mode d A term y wtb:Same(SourceDiagnosticStructures.lambdaWith mode p d A term y wtb)(SourceDiagnosticStructures.lambdaWith mode q d A term y wtb).
Proof.
 unfold SourceDiagnosticStructures.lambdaWith;destruct wtb;try apply reflexive.
 apply bind_same;[apply(equal p q Calls)|intros[]];[apply body|apply reflexive].
Qed.
Theorem eta mode d A term y:Same(SourceDiagnosticStructures.lambdaEta mode p d A term y)(SourceDiagnosticStructures.lambdaEta mode q d A term y).
Proof.
 unfold SourceDiagnosticStructures.lambdaEta;destruct(CoreCertificates.CoreCertificates.ioNeutral y);[|apply reflexive].
 apply bind_same;[apply SourceDiagnosticViewMajorBranches.major_type;exact Calls|intro;apply with_type].
Qed.
End Calls.
End SourceDiagnosticViewEta.
Print Assumptions SourceDiagnosticViewEta.eta.
