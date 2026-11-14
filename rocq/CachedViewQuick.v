(** Exact quick-equality results, including decisive Some false and the
    state handed to the fallback only on None. *)
From ConLeche Require Import Syntax CoreLiterals CachedState CachedCoreCalls CachedQuickEquality CachedQuickFallback
 CachedPointwise CachedViewLambdaEquality.
Unset Implicit Arguments.
Module CachedViewQuick.
Import CachedState CachedPointwise.
Section Calls.
Variables(p q:CachedCoreCalls.CoreFnsI).
Hypothesis Calls:CachedPointwise.Calls p q.
Theorem pi d A1 B1 A2 B2:Same(CachedQuickEquality.piI p d A1 B1 A2 B2)(CachedQuickEquality.piI q d A1 B1 A2 B2).
Proof. unfold CachedQuickEquality.piI;apply CachedViewLambdaEquality.opened;[exact Calls|intros;apply(equal p q Calls)]. Qed.
Theorem quick mode d a b:Same(CachedQuickEquality.quickI mode p d a b)(CachedQuickEquality.quickI mode q d a b).
Proof.
 unfold CachedQuickEquality.quickI;destruct(CoreLiterals.eqExpr a b);[apply reflexive|].
 destruct a,b;try apply reflexive.
 - apply bind_same;[apply CachedViewLambdaEquality.lambdas;exact Calls|intro;apply reflexive].
 - apply bind_same;[apply pi|intro;apply reflexive].
Qed.
Theorem fallback mode d a b next next':Same next next'->
 Same(CachedQuickFallback.runI mode p d a b next)(CachedQuickFallback.runI mode q d a b next').
Proof.
 intro Next;unfold CachedQuickFallback.runI;apply bind_same;[apply quick|intros[v|]];[apply reflexive|exact Next].
Qed.
End Calls.
End CachedViewQuick.
Print Assumptions CachedViewQuick.quick.
Print Assumptions CachedViewQuick.fallback.
