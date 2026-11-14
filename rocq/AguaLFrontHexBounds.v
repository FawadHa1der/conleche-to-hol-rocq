(** Numeric bounds derived from successful physical hexadecimal reads. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontHexValue AguaLFrontHexModel
 AguaLFrontHexArithmetic AguaLFrontHexWords.
Import X64Words AguaLFrontHexValue AguaLFrontHexModel AguaLFrontHexArithmetic AguaLFrontHexWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexBounds.
Local Opaque word U W add frontHexNibble.
Theorem front_hex3_range m ending index value : frontHex3Model m ending index=Some value -> U value<4096.
Proof.
 unfold frontHex3Model;
 repeat match goal with |- context[frontHexNibble ?c]=>let d:=fresh "digit" in
  destruct(frontHexNibble c)as[d|]eqn:? end;intro Run;try discriminate;injection Run as Value;subst value.
 change(U(hexWords3 digit digit0 digit1)<4096).
 rewrite front_hex_words3 by (eapply front_hex_nibble_range;eassumption).
 repeat match goal with H:frontHexNibble ?c=Some ?d|-_=>
  pose proof(front_hex_nibble_range c d H);clear H end;lia.
Qed.
Theorem front_hex4_range m ending index value : frontHex4Model m ending index=Some value -> U value<65536.
Proof.
 unfold frontHex4Model;
 repeat match goal with |- context[frontHexNibble ?c]=>let d:=fresh "digit" in
  destruct(frontHexNibble c)as[d|]eqn:? end;intro Run;try discriminate;injection Run as Value;subst value.
 change(U(hexWords4 digit digit0 digit1 digit2)<65536).
 rewrite front_hex_words4 by (eapply front_hex_nibble_range;eassumption).
 repeat match goal with H:frontHexNibble ?c=Some ?d|-_=>
  pose proof(front_hex_nibble_range c d H);clear H end;lia.
Qed.
Print Assumptions front_hex4_range.
End AguaLFrontHexBounds.
