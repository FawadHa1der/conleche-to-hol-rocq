(** Exact fast proposition gates followed by the same cached certificate. *)
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedPropositionCertificate
 CachedPointwise CachedViewPropRead CachedViewFabrication.
Unset Implicit Arguments.
Module CachedViewProposition.
Import CachedState CachedPointwise.
Theorem certificate p q a b:Calls p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.findTable a n=SourceIndex.findTable b n)->forall d x y,
 Same(CachedPropositionCertificate.propI p a d x y)(CachedPropositionCertificate.propI q b d x y).
Proof.
 intros C Read Table d x y;unfold CachedPropositionCertificate.propI.
 rewrite !(CachedViewPropRead.negative a b Read Table),!(CachedViewPropRead.positive a b Read Table).
 repeat match goal with |-Same(if ?c then _ else _)(if ?c then _ else _)=>destruct c end;
 try apply reflexive;apply CachedViewFabrication.proof_irrel;exact C.
Qed.
End CachedViewProposition.
Print Assumptions CachedViewProposition.certificate.
