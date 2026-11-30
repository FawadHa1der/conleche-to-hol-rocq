(** The decoded value at the end of a successful declaration append is
    determined by the complete before/after UTF-8 state relation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontDeclUtf8Append.
Import ListNotations AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontDeclUtf8Append.
Unset Implicit Arguments.
Module AguaLFrontFullDeclarationUtf8.
Theorem forall2_append_last A B (R:A->B->Prop) xs ys x y:
 Forall2 R xs ys->Forall2 R(xs++[x])(ys++[y])->R x y.
Proof.
 intro Before;induction Before;cbn;intro After;inversion After;subst.
 - assumption.
 - apply IHBefore;assumption.
Qed.
Theorem utf8_append_last raw rich declaration decoded:
 Utf8State raw rich->Utf8State(appendDeclaration raw declaration)(appendDeclaration rich decoded)->
 decodeDeclaration declaration=Some decoded.
Proof.
 intros Before After;exact(forall2_append_last _ _ _ _ _ declaration decoded(utf8_decls _ _ Before)(utf8_decls _ _ After)).
Qed.
End AguaLFrontFullDeclarationUtf8.
Print Assumptions AguaLFrontFullDeclarationUtf8.utf8_append_last.
