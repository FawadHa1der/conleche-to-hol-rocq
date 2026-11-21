(** Both actual reduce* comparisons share identical cache states while
    the stored pin is inspected at equal read-only overlay views. *)
From ConLeche Require Import Syntax SourceIndex SourceDiagnosticCore SourceDiagnosticReduce
 SourceDiagnosticPointwise CachedViewAxiomPins.
Unset Implicit Arguments.
Module SourceDiagnosticViewReduceCertificate.
Import SourceDiagnosticPointwise.
Theorem check p q a b afterA afterB c value:
 Calls p q->(forall n,SourceIndex.find a n=SourceIndex.find b n)->
 (forall n,SourceIndex.find afterA n=SourceIndex.find afterB n)->
 Same(SourceDiagnosticReduce.certificate p a afterA c value)(SourceDiagnosticReduce.certificate q b afterB c value).
Proof.
 intros Calls Read After;unfold SourceDiagnosticReduce.certificate.
 rewrite(CachedViewAxiomPins.stored afterA afterB After),(CachedViewAxiomPins.element a b Read),
 (CachedViewAxiomPins.guard a b Read).
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(equal p q Calls)|intro].
 apply bind_same;[apply reflexive|intro].
 apply bind_same;[apply(equal p q Calls)|intro;apply reflexive].
Qed.
End SourceDiagnosticViewReduceCertificate.
Print Assumptions SourceDiagnosticViewReduceCertificate.check.
