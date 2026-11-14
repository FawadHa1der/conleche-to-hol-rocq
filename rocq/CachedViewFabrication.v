(** Exact proof-irrelevance and verified/trusted fabrication execution. *)
From ConLeche Require Import Syntax CachedState CachedCoreCalls CachedProofIrrelevance CachedFabrication CachedPointwise.
Unset Implicit Arguments.
Module CachedViewFabrication.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem type_sort d a:Same(CachedProofIrrelevance.typeSortI p d a)(CachedProofIrrelevance.typeSortI q d a).
Proof.
 unfold CachedProofIrrelevance.typeSortI;apply bind_same;[exact(infer_io p q Calls d a)|intro ta].
 apply bind_same;[exact(infer_io p q Calls d ta)|intro tta;exact(normal p q Calls d tta)].
Qed.
Theorem proof_irrel d a b:Same(CachedProofIrrelevance.proofIrrelI p d a b)(CachedProofIrrelevance.proofIrrelI q d a b).
Proof.
 unfold CachedProofIrrelevance.proofIrrelI;apply bind_same;[apply type_sort|intro sa];destruct sa;try apply reflexive.
 apply bind_same;[apply reflexive|intro okA];apply bind_same;[apply type_sort|intro;apply reflexive].
Qed.
Theorem checked mode d tmaj major fab:
 Same(CachedFabrication.checkedFabricationI mode p d tmaj major fab)(CachedFabrication.checkedFabricationI mode q d tmaj major fab).
Proof.
 unfold CachedFabrication.checkedFabricationI;destruct(MajorPreparation.MajorPreparation.scopeAllowed d fab major);[|apply reflexive].
 apply bind_same;[exact(infer_io p q Calls d fab)|intro tfab].
 apply bind_same;[exact(equal p q Calls d tmaj tfab)|intros[]];[|apply reflexive].
 apply bind_same;[|intro;apply reflexive].
 unfold CachedFabrication.certAtI;destruct(verifiedChecks mode);[apply proof_irrel|apply reflexive].
Qed.
End Calls.
End CachedViewFabrication.
Print Assumptions CachedViewFabrication.checked.
