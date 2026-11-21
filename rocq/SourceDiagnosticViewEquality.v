(** Complete rich diagnostic definitional-equality body, including all quick,
    proposition, normalization, lazy and stuck phases and their cache states. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CoreDefEq CoreLiterals SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticEquality SourceDiagnosticEquality
 SourceDiagnosticPointwise SourceDiagnosticViewEqualityBasics SourceDiagnosticViewQuick SourceDiagnosticViewProposition SourceDiagnosticViewLazyLoop SourceDiagnosticViewLazyProjection SourceDiagnosticViewStuck.
Unset Implicit Arguments.
Module SourceDiagnosticViewEquality.
Import SourceDiagnosticState SourceDiagnosticPointwise CoreDefEq CoreLiterals.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem after mode d x y x2 y2:Same(SourceDiagnosticEquality.afterI mode p a d x y x2 y2)(SourceDiagnosticEquality.afterI mode q b d x y x2 y2).
Proof.
 unfold SourceDiagnosticEquality.afterI;destruct(eqExpr x2 x&&eqExpr y2 y);
 [apply SourceDiagnosticViewStuck.stuck;assumption|apply(equal p q Calls)].
Qed.
Theorem fallback mode d x y:Same(SourceDiagnosticEquality.fallbackI mode p a d x y)(SourceDiagnosticEquality.fallbackI mode q b d x y).
Proof.
 unfold SourceDiagnosticEquality.fallbackI;destruct(negb(headIsProj x)&&negb(headIsProj y));[apply SourceDiagnosticViewStuck.stuck;assumption|].
 apply SourceDiagnosticViewEqualityBasics.normalize_pair;[exact Calls|intros;apply after].
Qed.
Theorem tail mode d x y:Same(SourceDiagnosticEquality.tailI mode p a d x y)(SourceDiagnosticEquality.tailI mode q b d x y).
Proof.
 unfold SourceDiagnosticEquality.tailI;apply SourceDiagnosticViewEqualityBasics.alternative;
 [apply SourceDiagnosticViewLazyProjection.pair;assumption|apply fallback].
Qed.
Theorem lazy mode d x y:Same(SourceDiagnosticEquality.lazyI mode p a d x y)(SourceDiagnosticEquality.lazyI mode q b d x y).
Proof.
 unfold SourceDiagnosticEquality.lazyI;apply bind_same;[apply SourceDiagnosticViewLazyLoop.loop;assumption|intros[]];[apply reflexive|apply tail].
Qed.
Theorem normalized mode d x y:Same(SourceDiagnosticEquality.normalizedI mode p a d x y)(SourceDiagnosticEquality.normalizedI mode q b d x y).
Proof. unfold SourceDiagnosticEquality.normalizedI;apply SourceDiagnosticViewQuick.fallback;[exact Calls|apply lazy]. Qed.
Theorem normalize mode d x y:Same(SourceDiagnosticEquality.normalizeI mode p a d x y)(SourceDiagnosticEquality.normalizeI mode q b d x y).
Proof. unfold SourceDiagnosticEquality.normalizeI;apply SourceDiagnosticViewEqualityBasics.normalize_pair;[exact Calls|intros;apply normalized]. Qed.
Theorem proposition mode d x y:Same(SourceDiagnosticEquality.propI mode p a d x y)(SourceDiagnosticEquality.propI mode q b d x y).
Proof.
 unfold SourceDiagnosticEquality.propI;apply SourceDiagnosticViewEqualityBasics.alternative;
 [apply SourceDiagnosticViewProposition.certificate;assumption|apply normalize].
Qed.
Theorem front mode d x y:Same(SourceDiagnosticEquality.frontI mode p a d x y)(SourceDiagnosticEquality.frontI mode q b d x y).
Proof. unfold SourceDiagnosticEquality.frontI;apply SourceDiagnosticViewQuick.fallback;[exact Calls|apply proposition]. Qed.
Theorem boolean mode d x y:Same(SourceDiagnosticEquality.boolI mode p d x y)(SourceDiagnosticEquality.boolI mode q d x y).
Proof.
 unfold SourceDiagnosticEquality.boolI;destruct(isBoolTrue y&&(eager mode||negb(hasFvar x)));
 [apply SourceDiagnosticViewEqualityBasics.boolean;exact Calls|apply reflexive].
Qed.
Theorem body mode d x y:Same(SourceDiagnosticEquality.bodyI mode p a d x y)(SourceDiagnosticEquality.bodyI mode q b d x y).
Proof.
 unfold SourceDiagnosticEquality.bodyI;destruct(eqExpr x y);[apply reflexive|].
 apply SourceDiagnosticViewEqualityBasics.alternative;[apply boolean|apply front].
Qed.
End Reads.
End SourceDiagnosticViewEquality.
Print Assumptions SourceDiagnosticViewEquality.body.
