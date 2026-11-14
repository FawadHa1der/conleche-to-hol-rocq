(** Successful decoded codepoints exclude the Unicode surrogate interval,
    so Char.ofNat does not change them before source UTF8 serialization. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanFastHexWord ScanFastSurrogateWord
  ScanFastEscapeOne ScanFastEscapeRange.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanFastEscapeScalarValid.
Lemma continuation b j v : 57344<=fst(ScanFastEscapeOne.continuation b j v).
Proof.
  unfold ScanFastEscapeOne.continuation.
  repeat match goal with |- context[if ?x then _ else _]=>destruct x end.
  all: try(cbn[fst];lia).
  all: match goal with |- context[match ?x with Some _=>_ | None=>_ end]=>destruct x as[w|]end.
  all: try(cbn[fst];lia).
  destruct(w<?3072);cbn[fst];[lia|].
  pose proof(ScanFastSurrogateWord.code_bounds v w);lia.
Qed.
Theorem success b j cp next : ScanFastEscapeOne.escape b j=Some(cp,next) ->
  cp<55296 \/ 57344<=cp.
Proof.
  unfold ScanFastEscapeOne.escape.
  destruct(ScanFastEscapeOne.simple _)as[v|]eqn:S.
  - intro E;injection E as E K;subst cp;pose proof(ScanFastEscapeRange.simple _ _ S);left;lia.
  - destruct(negb _);[discriminate|].
    destruct(ScanFastHexWord.hex4 _ _)as[v|];[|discriminate].
    destruct((v<?55296)||(57344<=?v))eqn:H.
    + intro E;injection E as E K;subst cp;apply orb_true_iff in H;destruct H as[H|H].
      * left;apply Z.ltb_lt;exact H.
      * right;apply Z.leb_le;exact H.
    + destruct(56320<=?v).
      * intro E;injection E as E K;subst cp;right;lia.
      * intro E;injection E as E;pose proof(continuation b(j+1+1+1+1+1+1)%nat v)as scalar.
        rewrite E in scalar;right;exact scalar.
Qed.
End ScanFastEscapeScalarValid.
Print Assumptions ScanFastEscapeScalarValid.success.
