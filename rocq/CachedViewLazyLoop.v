(** Complete lazy comparison loop, including native arithmetic, offset
    certificates, finite tail budget and every delta-step outcome. *)
From ConLeche Require Import Syntax SourceIndex CoreDefEq CachedState CachedCoreCalls CachedLazyNative CachedLazyLoop
 CachedPointwise CachedViewEqualityBasics CachedViewNative CachedViewDelta.
Unset Implicit Arguments.
Module CachedViewLazyLoop.
Import CachedState CachedPointwise CoreDefEq.
Section Reads.
Variables(p q:CachedCoreCalls.CoreFnsI)(a b:SourceIndex.Indexed).
Hypothesis Calls:CachedPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem native d fold x y next next':Same next next'->
 Same(CachedLazyNative.runI p a d fold x y next)(CachedLazyNative.runI q b d fold x y next').
Proof.
 intro Next;unfold CachedLazyNative.runI;apply bind_same.
 - destruct fold;[apply CachedViewNative.reduce;assumption|apply reflexive].
 - intros[x2|].
   + apply bind_same;[exact(equal p q Calls d x2 y)|intro;apply reflexive].
   + apply bind_same;[destruct fold;[apply CachedViewNative.reduce;assumption|apply reflexive]|intros[y2|]];[|exact Next].
     apply bind_same;[exact(equal p q Calls d x y2)|intro;apply reflexive].
Qed.
Theorem step mode d x y:Same(CachedLazyLoop.stepI mode p a d x y)(CachedLazyLoop.stepI mode q b d x y).
Proof.
 unfold CachedLazyLoop.stepI;apply bind_same;[apply CachedViewEqualityBasics.offset;exact Calls|intros[v|]];[apply reflexive|].
 apply native,CachedViewDelta.step;assumption.
Qed.
Theorem loop budget:forall mode d x y,Same(CachedLazyLoop.loopI mode p a d budget x y)(CachedLazyLoop.loopI mode q b d budget x y).
Proof.
 induction budget as[|budget IH];intros mode d x y;[apply reflexive|].
 cbn[CachedLazyLoop.loopI];apply bind_same;[apply step|intros[]];cbn[CachedLazyLoop.finishI];try apply reflexive;apply IH.
Qed.
End Reads.
End CachedViewLazyLoop.
Print Assumptions CachedViewLazyLoop.loop.
