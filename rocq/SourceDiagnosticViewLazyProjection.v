(** Exact projection-pair lazy comparison and reduction fallback. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticLazy
 SourceDiagnosticPointwise SourceDiagnosticViewDelta SourceDiagnosticViewProjectionReduction.
Unset Implicit Arguments.
Module SourceDiagnosticViewLazyProjection.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Section Reads.
Variables(p q:SourceDiagnosticCore.CoreFns)(a b:SourceIndex.Indexed).
Hypothesis Calls:SourceDiagnosticPointwise.Calls p q.
Hypothesis Read:forall n,SourceIndex.find a n=SourceIndex.find b n.
Hypothesis Table:forall n,SourceIndex.findTable a n=SourceIndex.findTable b n.
Theorem fallback mode d sn i x y:
 Same(SourceDiagnosticLazy.projectionFallback mode p a d sn i x y)(SourceDiagnosticLazy.projectionFallback mode q b d sn i x y).
Proof.
 unfold SourceDiagnosticLazy.projectionFallback;apply bind_same;[apply SourceDiagnosticViewProjectionReduction.reduce;assumption|intros[x'|]];
 [|exact(equal p q Calls d x y)].
 apply bind_same;[apply SourceDiagnosticViewProjectionReduction.reduce;assumption|intros[y'|]];apply(equal p q Calls).
Qed.
Theorem loop budget:forall mode d sn i x y,
 Same(SourceDiagnosticLazy.projectionLoop mode p a d sn i budget x y)(SourceDiagnosticLazy.projectionLoop mode q b d sn i budget x y).
Proof.
 induction budget as[|budget IH];intros mode d sn i x y;[apply reflexive|].
 cbn[SourceDiagnosticLazy.projectionLoop];apply bind_same;[apply SourceDiagnosticViewDelta.step;assumption|intros[]];
 try apply reflexive;try apply fallback;apply IH.
Qed.
Theorem pair mode d x y:Same(SourceDiagnosticLazy.pairI mode p a d x y)(SourceDiagnosticLazy.pairI mode q b d x y).
Proof.
 unfold SourceDiagnosticLazy.pairI;destruct x,y;try apply reflexive.
 match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;[apply loop|apply reflexive].
Qed.
End Reads.
End SourceDiagnosticViewLazyProjection.
Print Assumptions SourceDiagnosticViewLazyProjection.pair.
