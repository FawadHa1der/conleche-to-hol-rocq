(** Complete physical escape decoding, including malformed escapes, agrees
    exactly with the scalar decoder and its consumed-byte count. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandleBitOps AguaLFrontHexModel
 AguaLFrontEscapeModel AguaLFrontEscapeScalar AguaLFrontEscapeFetch AguaLFrontSurrogateScalar.
Import ListNotations X64Words AguaLArenaHandleBitOps AguaLFrontHexModel
 AguaLFrontEscapeModel AguaLFrontEscapeScalar AguaLFrontEscapeFetch AguaLFrontSurrogateScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeScalarRefinement.
Definition escapeScalarWords index (decoded:option(Z*Z)) := match decoded with
 | None=>[W 0;W 0;W 0]
 | Some(cp,consumed)=>[W 1;W cp;add index(W consumed)] end.
Local Opaque word U W add escapeSurScalar.
Theorem escape_one_scalar m ending index :
 escapeOneModel m ending index=
 escapeScalarWords index(escapeOneScalar(escapeFetch m ending index)).
Proof.
 unfold escapeOneScalar.
 change 3 with(2+1);change 4 with(2+2);change 5 with(2+3);rewrite <-escape_fetch_hex4.
 unfold escapeOneModel.
 unfold escapeFetch,eqb.
 rewrite (word_constant_value 34),(word_constant_value 92),(word_constant_value 47),
 (word_constant_value 98),(word_constant_value 102),(word_constant_value 110),
 (word_constant_value 114),(word_constant_value 116),(word_constant_value 117),
 (word_constant_value 55296),(word_constant_value 57344),(word_constant_value 56320)
 by (unfold wordModulus;lia).
 repeat first [progress unfold escapeFetch | progress cbn [option_map escapeScalarWords fst snd] | rewrite W_U | rewrite escape_surrogate_scalar | reflexivity |
  match goal with
  | |- context[if ?c then _ else _]=>destruct c
  | |- context[frontHex4Model ?mem ?e ?i]=>destruct(frontHex4Model mem e i)as[value|]
  | |- context[escapeSurScalar ?f ?v]=>destruct(escapeSurScalar f v)as[cp count]
  end].
Qed.
Print Assumptions escape_one_scalar.
End AguaLFrontEscapeScalarRefinement.
