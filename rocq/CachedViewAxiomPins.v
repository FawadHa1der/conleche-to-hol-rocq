(** All axiom and reduce-operation pin guards depend only on pointwise
    constant lookup, including their exact short-circuit behavior. *)
From ConLeche Require Import Syntax SourceIndex CachedAxiomPins CachedViewGuards.
Unset Implicit Arguments.
Module CachedViewAxiomPins.
Section Reads.
Variables(a b:SourceIndex.Indexed).
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem equality:CachedAxiomPins.eqPresent a=CachedAxiomPins.eqPresent b.
Proof. unfold CachedAxiomPins.eqPresent;rewrite Read;reflexivity. Qed.
Theorem standard cv:CachedAxiomPins.standard a cv=CachedAxiomPins.standard b cv.
Proof. unfold CachedAxiomPins.standard;rewrite equality;repeat rewrite Read;reflexivity. Qed.
Theorem trust cv:CachedAxiomPins.trustCompiler a cv=CachedAxiomPins.trustCompiler b cv.
Proof. unfold CachedAxiomPins.trustCompiler;repeat rewrite Read;reflexivity. Qed.
Theorem stored c:CachedAxiomPins.reduceStored a c=CachedAxiomPins.reduceStored b c.
Proof. unfold CachedAxiomPins.reduceStored;rewrite Read;reflexivity. Qed.
Theorem element c:CachedAxiomPins.reduceElem a c=CachedAxiomPins.reduceElem b c.
Proof. unfold CachedAxiomPins.reduceElem;repeat rewrite Read;reflexivity. Qed.
Theorem of_reduce cv:CachedAxiomPins.ofReduce a cv=CachedAxiomPins.ofReduce b cv.
Proof. unfold CachedAxiomPins.ofReduce;rewrite equality,element,stored;reflexivity. Qed.
Theorem guard c:CachedAxiomPins.reduceGuard a c=CachedAxiomPins.reduceGuard b c.
Proof. unfold CachedAxiomPins.reduceGuard;rewrite(CachedViewGuards.resolution a b Read);reflexivity. Qed.
End Reads.
End CachedViewAxiomPins.
Print Assumptions CachedViewAxiomPins.standard.
Print Assumptions CachedViewAxiomPins.guard.
