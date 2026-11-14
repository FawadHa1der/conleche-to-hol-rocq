(** Exact projection-pair lazy comparison and reduction fallback. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedLazyProjection
 CachedPointwise CachedViewDelta CachedViewProjectionReduction.
Unset Implicit Arguments.
Module CachedViewLazyProjection.
Import CachedState CachedPointwise.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem fallback mode d sn i x y:
 Same(CachedLazyProjection.fallbackI mode p a d sn i x y)(CachedLazyProjection.fallbackI mode q b d sn i x y).
Proof.
 unfold CachedLazyProjection.fallbackI;apply bind_same;[apply CachedViewProjectionReduction.reduce;assumption|intros[x'|]];
 [|exact(equal p q Calls d x y)].
 apply bind_same;[apply CachedViewProjectionReduction.reduce;assumption|intros[y'|]];apply(equal p q Calls).
Qed.
Theorem loop budget:forall mode d sn i x y,
 Same(CachedLazyProjection.loopI mode p a d sn i budget x y)(CachedLazyProjection.loopI mode q b d sn i budget x y).
Proof.
 induction budget as[|budget IH];intros mode d sn i x y;[apply reflexive|].
 cbn[CachedLazyProjection.loopI];apply bind_same;[apply CachedViewDelta.step;assumption|intros[]];
 try apply reflexive;try apply fallback;apply IH.
Qed.
Theorem pair mode d x y:Same(CachedLazyProjection.pairI mode p a d x y)(CachedLazyProjection.pairI mode q b d x y).
Proof.
 unfold CachedLazyProjection.pairI;destruct x,y;try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[apply loop|apply reflexive].
Qed.
End Reads.
End CachedViewLazyProjection.
Print Assumptions CachedViewLazyProjection.pair.
