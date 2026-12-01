(** The source's pure syntax primitives perform no deferred reads and
    preserve the complete cache. Pointer sharing remains a separate
    native implementation correspondence. *)
From ConLeche Require Import Syntax SourceDiagnosticSyntax SourcePromiseState.
Unset Implicit Arguments.
Module SourcePromiseSyntax.
Module S:=SourcePromiseState.
Module D:=SourceDiagnosticSyntax.
Definition inst1 e v d:=S.pure(D.inst1 e v d).
Definition abstract1 e d:=S.pure(D.abstract1 e d).
Definition abstractRange e d k:=S.pure(D.abstractRange e d k).
Definition reverse e vs d:=S.pure(D.reverse e vs d).
Theorem inst1_same fe e v d:S.Same fe(inst1 e v d)(D.inst1 e v d).
Proof. apply S.pure_same. Qed.
Theorem abstract1_same fe e d:S.Same fe(abstract1 e d)(D.abstract1 e d).
Proof. apply S.pure_same. Qed.
Theorem range_same fe e d k:S.Same fe(abstractRange e d k)(D.abstractRange e d k).
Proof. apply S.pure_same. Qed.
Theorem reverse_same fe e vs d:S.Same fe(reverse e vs d)(D.reverse e vs d).
Proof. apply S.pure_same. Qed.
End SourcePromiseSyntax.
Print Assumptions SourcePromiseSyntax.reverse_same.
