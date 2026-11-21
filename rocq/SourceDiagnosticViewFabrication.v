(** Exact proof-irrelevance and verified/trusted fabrication execution. *)
From ConLeche Require Import Syntax SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticRescueCalls SourceDiagnosticRescueCalls SourceDiagnosticPointwise.
Unset Implicit Arguments.
Module SourceDiagnosticViewFabrication.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Calls.
Variables(p q:SourceDiagnosticCore.CoreFns).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Theorem type_sort d a:Same(SourceDiagnosticRescueCalls.typeSortI p d a)(SourceDiagnosticRescueCalls.typeSortI q d a).
Proof.
 unfold SourceDiagnosticRescueCalls.typeSortI;apply bind_same;[exact(infer_io p q Calls d a)|intro ta].
 apply bind_same;[exact(infer_io p q Calls d ta)|intro tta;exact(normal p q Calls d tta)].
Qed.
Theorem proof_irrel d a b:Same(SourceDiagnosticRescueCalls.proofIrrelI p d a b)(SourceDiagnosticRescueCalls.proofIrrelI q d a b).
Proof.
 unfold SourceDiagnosticRescueCalls.proofIrrelI;apply bind_same;[apply type_sort|intro sa];destruct sa;try apply reflexive.
 apply bind_same;[apply reflexive|intro okA];apply bind_same;[apply type_sort|intro;apply reflexive].
Qed.
Theorem checked mode d tmaj major fab:
 Same(SourceDiagnosticRescueCalls.checkedFabricationI mode p d tmaj major fab)(SourceDiagnosticRescueCalls.checkedFabricationI mode q d tmaj major fab).
Proof.
 unfold SourceDiagnosticRescueCalls.checkedFabricationI;destruct(MajorPreparation.MajorPreparation.scopeAllowed d fab major);[|apply reflexive].
 apply bind_same;[exact(infer_io p q Calls d fab)|intro tfab].
 apply bind_same;[exact(equal p q Calls d tmaj tfab)|intros[]];[|apply reflexive].
 apply bind_same;[|intro;apply reflexive].
 unfold SourceDiagnosticRescueCalls.certAtI;destruct(verifiedChecks mode);[apply proof_irrel|apply reflexive].
Qed.
End Calls.
End SourceDiagnosticViewFabrication.
Print Assumptions SourceDiagnosticViewFabrication.checked.
