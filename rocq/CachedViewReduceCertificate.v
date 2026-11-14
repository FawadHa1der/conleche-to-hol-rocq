(** Both actual reduce* comparisons share identical cache states while
    the stored pin is inspected at equal read-only overlay views. *)
From ConLeche Require Import Syntax SourceIndex CachedCoreCalls CachedReduceCertificate
 CachedPointwise CachedViewAxiomPins.
Unset Implicit Arguments.
Module CachedViewReduceCertificate.
Import CachedPointwise.
Theorem check p q a b afterA afterB c value:
 Calls p q->(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(CachedReduceCertificate.check p a afterA c value)(CachedReduceCertificate.check q b afterB c value).
Proof.
 intros Calls Read After;unfold CachedReduceCertificate.check.
 rewrite(CachedViewAxiomPins.stored afterA afterB After),(CachedViewAxiomPins.element a b Read),
 (CachedViewAxiomPins.guard a b Read).
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(equal p q Calls)|intro].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply(equal p q Calls)|intro;apply reflexive].
Qed.
End CachedViewReduceCertificate.
Print Assumptions CachedViewReduceCertificate.check.
