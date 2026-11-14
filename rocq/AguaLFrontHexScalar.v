(** The physical hexadecimal reader agrees with unsigned scalar digit assembly.
    These equations retain the real end-of-input zero sentinel and word cursors. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaLFrontByteIn AguaLFrontHexValue
 AguaLFrontHexModel AguaLFrontHexArithmetic AguaLFrontHexWords.
Import X64Words X64CompilerBin AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexModel
 AguaLFrontHexArithmetic AguaLFrontHexWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexScalar.
Definition hexScalar3 a b c := match hexDigitZ a,hexDigitZ b,hexDigitZ c with
 | Some x,Some y,Some z=>Some(x*256+y*16+z) | _,_,_=>None end.
Definition hexScalar4 a b c d := match hexDigitZ a,hexDigitZ b,hexDigitZ c,hexDigitZ d with
 | Some x,Some y,Some z,Some w=>Some(x*4096+y*256+z*16+w) | _,_,_,_=>None end.
Local Opaque word U W add frontByteAt frontHexNibble.
Lemma front_hex3_scalar m ending index :
 option_map U(frontHex3Model m ending index)=
 hexScalar3 (U(frontByteAt m ending index))
  (U(frontByteAt m ending (add index (W 1)))) (U(frontByteAt m ending (add index (W 2)))).
Proof.
 unfold frontHex3Model,hexScalar3;rewrite <-!front_hex_nibble_arithmetic.
 repeat match goal with |- context[frontHexNibble ?c]=>let d:=fresh "digit" in
   destruct(frontHexNibble c) as [d|] eqn:? end;cbn[option_map];try reflexivity.
 f_equal;apply front_hex_words3;eapply front_hex_nibble_range;eassumption.
Qed.
Lemma front_hex4_scalar m ending index :
 option_map U(frontHex4Model m ending index)=
 hexScalar4 (U(frontByteAt m ending index))
  (U(frontByteAt m ending (add index (W 1)))) (U(frontByteAt m ending (add index (W 2))))
  (U(frontByteAt m ending (add index (W 3)))).
Proof.
 unfold frontHex4Model,hexScalar4;rewrite <-!front_hex_nibble_arithmetic.
 repeat match goal with |- context[frontHexNibble ?c]=>let d:=fresh "digit" in
   destruct(frontHexNibble c) as [d|] eqn:? end;cbn[option_map];try reflexivity.
 f_equal;apply front_hex_words4;eapply front_hex_nibble_range;eassumption.
Qed.
Print Assumptions front_hex4_scalar.
End AguaLFrontHexScalar.
