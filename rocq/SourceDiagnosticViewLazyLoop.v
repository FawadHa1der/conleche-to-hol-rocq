(** Complete lazy comparison loop, including native arithmetic, offset
    certificates, finite tail budget and every delta-step outcome. *)
From ConLeche Require Import Syntax SourceIndex CoreDefEq SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticLazy SourceDiagnosticLazy
 SourceDiagnosticPointwise SourceDiagnosticViewEqualityBasics SourceDiagnosticViewNative SourceDiagnosticViewDelta.
Unset Implicit Arguments.
Module SourceDiagnosticViewLazyLoop.
Import SourceDiagnosticState SourceDiagnosticPointwise CoreDefEq.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Theorem native d fold x y next next':Same next next'->
 Same(SourceDiagnosticLazy.nativeI p a d fold x y next)(SourceDiagnosticLazy.nativeI q b d fold x y next').
Proof.
 intro Next;unfold SourceDiagnosticLazy.nativeI;apply bind_same.
 - destruct fold;[apply SourceDiagnosticViewNative.reduce;assumption|apply reflexive].
 - intros[x2|].
   + apply bind_same;[exact(equal p q Calls d x2 y)|intro;apply reflexive].
   + apply bind_same;[destruct fold;[apply SourceDiagnosticViewNative.reduce;assumption|apply reflexive]|intros[y2|]];[|exact Next].
     apply bind_same;[exact(equal p q Calls d x y2)|intro;apply reflexive].
Qed.
Theorem step mode d x y:Same(SourceDiagnosticLazy.stepI mode p a d x y)(SourceDiagnosticLazy.stepI mode q b d x y).
Proof.
 unfold SourceDiagnosticLazy.stepI;apply bind_same;[apply SourceDiagnosticViewEqualityBasics.offset;exact Calls|intros[v|]];[apply reflexive|].
 apply native,SourceDiagnosticViewDelta.step;assumption.
Qed.
Theorem loop budget:forall mode d x y,Same(SourceDiagnosticLazy.loopI mode p a d budget x y)(SourceDiagnosticLazy.loopI mode q b d budget x y).
Proof.
 induction budget as[|budget IH];intros mode d x y;[apply reflexive|].
 cbn[SourceDiagnosticLazy.loopI];apply bind_same;[apply step|intros[]];cbn[SourceDiagnosticLazy.finishI];try apply reflexive;apply IH.
Qed.
End Reads.
End SourceDiagnosticViewLazyLoop.
Print Assumptions SourceDiagnosticViewLazyLoop.loop.
