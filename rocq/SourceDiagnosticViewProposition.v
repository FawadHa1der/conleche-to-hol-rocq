(** Exact fast proposition gates followed by the same cached certificate. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticStructures
 SourceDiagnosticPointwise CachedViewPropRead SourceDiagnosticViewFabrication.
Unset Implicit Arguments.
Module SourceDiagnosticViewProposition.
Import SourceDiagnosticState SourceDiagnosticPointwise.
Theorem certificate p q a b:Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->forall d x y,
 Same(SourceDiagnosticStructures.propI p a d x y)(SourceDiagnosticStructures.propI q b d x y).
Proof.
 intros C Read Table d x y;unfold SourceDiagnosticStructures.propI.
 rewrite !(CachedViewPropRead.negative a b Read Table),!(CachedViewPropRead.positive a b Read Table).
 repeat match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
 try apply reflexive;apply SourceDiagnosticViewFabrication.proof_irrel;exact C.
Qed.
End SourceDiagnosticViewProposition.
Print Assumptions SourceDiagnosticViewProposition.certificate.
