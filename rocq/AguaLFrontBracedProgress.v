(** Strict progress of every continuing structural metadata iteration.
    Nesting-counter wrap does not affect cursor progress or termination. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontStrCloseProgress
 AguaLFrontBracedCode AguaLFrontBracedQuoted.
Import ListNotations X64Words AguaL AguaLFrontStrCloseProgress AguaLFrontBracedCode AguaLFrontBracedQuoted.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBracedProgress.
Local Opaque word byte U W B UB eqb add sub.
Lemma braced_punctuation_progress s q t:
 U(locals s 0%nat)<U(len8(heap s)243) ->bracedPunctuationModel s=(q,t) ->
 heap t=heap s /\q<>Broke /\(q=Normal ->U(locals s 0%nat)<U(locals t 0%nat)<=U(len8(heap s)243)).
Proof.
 intro Inside;unfold bracedPunctuationModel.
 destruct(eqb(locals s 2%nat)(W 10));
 [|destruct(eqb(locals s 2%nat)(W 123)||eqb(locals s 2%nat)(W 91));
 [|destruct(eqb(locals s 2%nat)(W 125)||eqb(locals s 2%nat)(W 93));
 [destruct(eqb(locals s 1%nat)(W 0))|]]].
 all:intro Run;inversion Run;subst;split;[reflexivity|split;[discriminate|intro Normal]];try discriminate.
 all:cbn[setLoc locals Nat.eqb];rewrite(str_close_add_one _ _ Inside);lia.
Qed.
Theorem braced_body_progress s q t:
 U(locals s 0%nat)<U(len8(heap s)243) ->bracedBodyModel s=(q,t) ->
 heap t=heap s /\q<>Broke /\(q=Normal ->U(locals s 0%nat)<U(locals t 0%nat)<=U(len8(heap s)243)).
Proof.
 intro Inside;unfold bracedBodyModel;
 set(c:=W(UB(getD(B 0)(bytes(heap s)243)(U(locals s 0%nat))))).
 destruct(eqb c(W 34));[exact(braced_quoted_progress(setLoc s 2 c)q t Inside)|
 exact(braced_punctuation_progress(setLoc s 2 c)q t Inside)].
Qed.
End AguaLFrontBracedProgress.
Print Assumptions AguaLFrontBracedProgress.braced_body_progress.
