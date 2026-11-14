(** Exact scalar values of the three- and four-nibble instruction trees. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLFrontHexPacking.
Import X64Words X64CompilerBin AguaLFrontHexPacking.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexWords.
Local Opaque word U W.
Definition hexWords3 a b c := evalBin BOr (evalBin BOr (evalBin BShl a (W 8)) (evalBin BShl b (W 4))) c.
Definition hexWords4 a b c d := evalBin BOr (evalBin BOr (evalBin BOr
  (evalBin BShl a (W 12)) (evalBin BShl b (W 8))) (evalBin BShl c (W 4))) d.
Lemma front_hex_words3 a b c : U a<16 -> U b<16 -> U c<16 ->
  U(hexWords3 a b c)=U a*256+U b*16+U c.
Proof.
  intros A B C;pose proof(U_range a) as AR;pose proof(U_range b) as BR;pose proof(U_range c) as CR.
  assert (AS:U(evalBin BShl a (W 8))=U a*256).
  { apply front_shift_left;[lia|unfold wordModulus;cbn;lia]. }
  assert (BS:U(evalBin BShl b (W 4))=U b*16).
  { apply front_shift_left;[lia|unfold wordModulus;cbn;lia]. }
  assert (AB:U(evalBin BOr (evalBin BShl a (W 8)) (evalBin BShl b (W 4)))=U a*256+U b*16).
  { rewrite (front_or_arithmetic _ _ (U a) 8);rewrite ?AS,?BS;cbn;unfold wordModulus;lia. }
  unfold hexWords3;rewrite(front_or_arithmetic _ _ (U a*16+U b) 4);
    rewrite ?AB;cbn;unfold wordModulus;lia.
Qed.
Lemma front_hex_words4 a b c d : U a<16 -> U b<16 -> U c<16 -> U d<16 ->
  U(hexWords4 a b c d)=U a*4096+U b*256+U c*16+U d.
Proof.
  intros A B C D;pose proof(U_range a) as AR;pose proof(U_range b) as BR;
    pose proof(U_range c) as CR;pose proof(U_range d) as DR.
  assert (AS:U(evalBin BShl a (W 12))=U a*4096).
  { apply front_shift_left;[lia|unfold wordModulus;cbn;lia]. }
  assert (BS:U(evalBin BShl b (W 8))=U b*256).
  { apply front_shift_left;[lia|unfold wordModulus;cbn;lia]. }
  assert (CS:U(evalBin BShl c (W 4))=U c*16).
  { apply front_shift_left;[lia|unfold wordModulus;cbn;lia]. }
  assert (AB:U(evalBin BOr (evalBin BShl a (W 12)) (evalBin BShl b (W 8)))=U a*4096+U b*256).
  { rewrite (front_or_arithmetic _ _ (U a) 12);rewrite ?AS,?BS;cbn;unfold wordModulus;lia. }
  assert (ABC:U(evalBin BOr (evalBin BOr (evalBin BShl a (W 12)) (evalBin BShl b (W 8)))
    (evalBin BShl c (W 4)))=U a*4096+U b*256+U c*16).
  { rewrite (front_or_arithmetic _ _ (U a*16+U b) 8);rewrite ?AB,?CS;cbn;unfold wordModulus;lia. }
  unfold hexWords4;rewrite(front_or_arithmetic _ _ ((U a*16+U b)*16+U c) 4);
    rewrite ?ABC;cbn;unfold wordModulus;lia.
Qed.
Print Assumptions front_hex_words4.
End AguaLFrontHexWords.
