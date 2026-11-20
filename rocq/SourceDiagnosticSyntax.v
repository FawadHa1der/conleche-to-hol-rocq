(** The actual pure syntax operations in the diagnostic-preserving state
    monad. These retain the same optimized structural values and state as
    the existing source wrappers; pointer sharing is a separate boundary. *)
From ConLeche Require Import Syntax CachedState CachedPrimitiveSyntax
 CachedReverseBulk SourceDiagnosticState.
Unset Implicit Arguments.
Module SourceDiagnosticSyntax.
Module S:=SourceDiagnosticState.
Definition inst1 e v d:=S.ret(CachedPrimitiveSyntax.instantiate1P v e d).
Definition abstract1 e d:=S.ret(CachedPrimitiveSyntax.abstract1P d e 0).
Definition abstractRange e d k:=S.ret(CachedPrimitiveSyntax.abstractRangeP d k e 0).
Definition reverse e vs d:=S.ret(CachedReverseBulk.instantiateRev e vs d).
Theorem inst1_refines e v d:S.Refines(inst1 e v d)(CachedPrimitiveSyntax.inst1M e v d).
Proof. intro s;reflexivity. Qed.
Theorem abstract1_refines e d:S.Refines(abstract1 e d)(CachedPrimitiveSyntax.abstract1M e d).
Proof. intro s;reflexivity. Qed.
Theorem range_refines e d k:S.Refines(abstractRange e d k)(CachedPrimitiveSyntax.abstractRangeM e d k).
Proof. intro s;reflexivity. Qed.
Theorem reverse_refines e vs d:S.Refines(reverse e vs d)(CachedReverseBulk.instListRevM e vs d).
Proof. intro s;reflexivity. Qed.
End SourceDiagnosticSyntax.
Print Assumptions SourceDiagnosticSyntax.reverse_refines.
