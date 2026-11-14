(** Actual newline, mixed-bracket and counter branches execute exactly the
    word-level model; no classification or execution certificate is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontBracedCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontBracedCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedPunctuation.
Local Opaque word byte U W eqb add sub.
Lemma braced_open s:evalC bracedOpen s=Ok(eqb(locals s 2%nat)(W 123)||eqb(locals s 2%nat)(W 91)).
Proof. unfold bracedOpen;cbn[evalC evalE evalCmp bind];destruct(eqb(locals s 2%nat)(W 123));reflexivity. Qed.
Lemma braced_close s:evalC bracedClose s=Ok(eqb(locals s 2%nat)(W 125)||eqb(locals s 2%nat)(W 93)).
Proof. unfold bracedClose;cbn[evalC evalE evalCmp bind];destruct(eqb(locals s 2%nat)(W 125));reflexivity. Qed.
Theorem braced_punctuation_complete p call s:step p call bracedPunctuation s=Ok(bracedPunctuationModel s).
Proof.
 unfold bracedPunctuation,bracedPunctuationModel;cbn[step evalC evalE evalCmp bind].
 destruct(eqb(locals s 2%nat)(W 10));cbn[bind];[reflexivity|].
 rewrite braced_open;destruct(eqb(locals s 2%nat)(W 123)||eqb(locals s 2%nat)(W 91));cbn[bind];[reflexivity|].
 rewrite braced_close;destruct(eqb(locals s 2%nat)(W 125)||eqb(locals s 2%nat)(W 93));cbn[bind];[|reflexivity].
 cbn[step evalC evalE evalCmp bind];destruct(eqb(locals s 1%nat)(W 0));reflexivity.
Qed.
End AguaLFrontBracedPunctuation.
Print Assumptions AguaLFrontBracedPunctuation.braced_punctuation_complete.
