(** Complete cached definitional-equality body, including all quick,
    proposition, normalization, lazy and stuck phases and their cache states. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax SourceIndex CoreDefEq CoreLiterals CachedState CachedCoreCalls CachedEqualityTail CachedEqualityBody
 CachedPointwise CachedViewEqualityBasics CachedViewQuick CachedViewProposition CachedViewLazyLoop CachedViewLazyProjection CachedViewStuck.
Unset Implicit Arguments.
Module CachedViewEquality.
Import CachedState CachedPointwise CoreDefEq CoreLiterals.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem after mode d x y x2 y2:Same(CachedEqualityTail.afterI mode p a d x y x2 y2)(CachedEqualityTail.afterI mode q b d x y x2 y2).
Proof.
 unfold CachedEqualityTail.afterI;destruct(eqExpr x2 x&&eqExpr y2 y);
 [apply CachedViewStuck.stuck;assumption|apply(equal p q Calls)].
Qed.
Theorem fallback mode d x y:Same(CachedEqualityTail.fallbackI mode p a d x y)(CachedEqualityTail.fallbackI mode q b d x y).
Proof.
 unfold CachedEqualityTail.fallbackI;destruct(negb(headIsProj x)&&negb(headIsProj y));[apply CachedViewStuck.stuck;assumption|].
 apply CachedViewEqualityBasics.normalize_pair;[exact Calls|intros;apply after].
Qed.
Theorem tail mode d x y:Same(CachedEqualityTail.tailI mode p a d x y)(CachedEqualityTail.tailI mode q b d x y).
Proof.
 unfold CachedEqualityTail.tailI;apply CachedViewEqualityBasics.alternative;
 [apply CachedViewLazyProjection.pair;assumption|apply fallback].
Qed.
Theorem lazy mode d x y:Same(CachedEqualityBody.lazyI mode p a d x y)(CachedEqualityBody.lazyI mode q b d x y).
Proof.
 unfold CachedEqualityBody.lazyI;apply bind_same;[apply CachedViewLazyLoop.loop;assumption|intros[]];[apply reflexive|apply tail].
Qed.
Theorem normalized mode d x y:Same(CachedEqualityBody.normalizedI mode p a d x y)(CachedEqualityBody.normalizedI mode q b d x y).
Proof. unfold CachedEqualityBody.normalizedI;apply CachedViewQuick.fallback;[exact Calls|apply lazy]. Qed.
Theorem normalize mode d x y:Same(CachedEqualityBody.normalizeI mode p a d x y)(CachedEqualityBody.normalizeI mode q b d x y).
Proof. unfold CachedEqualityBody.normalizeI;apply CachedViewEqualityBasics.normalize_pair;[exact Calls|intros;apply normalized]. Qed.
Theorem proposition mode d x y:Same(CachedEqualityBody.propI mode p a d x y)(CachedEqualityBody.propI mode q b d x y).
Proof.
 unfold CachedEqualityBody.propI;apply CachedViewEqualityBasics.alternative;
 [apply CachedViewProposition.certificate;assumption|apply normalize].
Qed.
Theorem front mode d x y:Same(CachedEqualityBody.frontI mode p a d x y)(CachedEqualityBody.frontI mode q b d x y).
Proof. unfold CachedEqualityBody.frontI;apply CachedViewQuick.fallback;[exact Calls|apply proposition]. Qed.
Theorem boolean mode d x y:Same(CachedEqualityBody.boolI mode p d x y)(CachedEqualityBody.boolI mode q d x y).
Proof.
 unfold CachedEqualityBody.boolI;destruct(isBoolTrue y&&(eager mode||negb(hasFvar x)));
 [apply CachedViewEqualityBasics.boolean;exact Calls|apply reflexive].
Qed.
Theorem body mode d x y:Same(CachedEqualityBody.bodyI mode p a d x y)(CachedEqualityBody.bodyI mode q b d x y).
Proof.
 unfold CachedEqualityBody.bodyI;destruct(eqExpr x y);[apply reflexive|].
 apply CachedViewEqualityBasics.alternative;[apply boolean|apply front].
Qed.
End Reads.
End CachedViewEquality.
Print Assumptions CachedViewEquality.body.
