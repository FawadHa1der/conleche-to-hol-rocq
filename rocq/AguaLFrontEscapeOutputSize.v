(** Escape encoding never emits more bytes than the exact decoder consumes.
    The short two-byte escapes are ASCII; Unicode branches consume six or
    twelve bytes and emit at most four. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontHexScalar
  AguaLFrontEscapeScalar AguaLFrontEscapeScalarFacts AguaLFrontUtf8Model.
Import X64Words AguaLArenaHandleBitOps AguaLFrontHexScalar AguaLFrontEscapeScalar
  AguaLFrontEscapeScalarFacts AguaLFrontUtf8Model.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeOutputSize.
Lemma escape_scalar_two fetch cp : escapeOneScalar fetch=Some(cp,2) -> 0<=cp<128.
Proof.
  unfold escapeOneScalar;remember(fetch 1)as c.
  destruct((c=?34)||((c=?92)||(c=?47)))eqn:Simple.
  - intro Run;injection Run as Value;subst cp.
    repeat rewrite orb_true_iff in Simple.
    destruct Simple as [A|[A|A]];apply Z.eqb_eq in A;lia.
  - unfold escapeSurScalar.
    repeat match goal with
    | |-context[if ?test then _ else _]=>destruct test
    | |-context[hexScalar4 ?a ?b ?c ?d]=>destruct(hexScalar4 a b c d)
    | |-context[hexScalar3 ?a ?b ?c]=>destruct(hexScalar3 a b c)
    end;intro Run;try discriminate;injection Run as Value;subst cp;lia.
Qed.
Local Opaque word byte U W.
Lemma utf8_ascii_length cp : U cp<128 -> List.length(utf8Words cp)=1%nat.
Proof.
  intro Ascii;unfold utf8Words;rewrite(word_constant_value 128)by(unfold wordModulus;lia).
  rewrite(proj2(Z.ltb_lt (U cp)128)Ascii);reflexivity.
Qed.
Theorem escape_output_size fetch cp consumed : escapeOneScalar fetch=Some(cp,consumed) ->
  Z.of_nat(List.length(utf8Words(W cp)))<=consumed.
Proof.
  intro Run;destruct(escape_scalar_consumed fetch cp consumed Run)as[Two|[Six|Twelve]];subst consumed.
  - pose proof(escape_scalar_two fetch cp Run)as Ascii.
    rewrite utf8_ascii_length;[lia|rewrite word_constant_value by(unfold wordModulus;lia);lia].
  - pose proof(utf8_words_length(W cp));lia.
  - pose proof(utf8_words_length(W cp));lia.
Qed.
Print Assumptions escape_output_size.
End AguaLFrontEscapeOutputSize.
