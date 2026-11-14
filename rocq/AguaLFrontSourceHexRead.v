(** The actual physical four-digit reader returns exactly the source parser's
    hexadecimal value at the corresponding bounded-input cursor. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontByteIn AguaLFrontHexModel AguaLFrontHexScalar
 AguaLFrontInputList AguaLFrontInputOffset AguaLFrontSourceHex Scan.
Import X64Words AguaLFrontByteIn AguaLFrontHexModel AguaLFrontHexScalar
 AguaLFrontInputList AguaLFrontInputOffset AguaLFrontSourceHex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceHexRead.
Local Opaque word byte U W add frontInput.
Theorem front_hex4_source m ending index : Z.of_nat ending<wordModulus ->
 Z.of_nat(index+3)<wordModulus ->
 option_map U(frontHex4Model m (W(Z.of_nat ending))(W(Z.of_nat index)))=
 option_map Z.of_nat(Scan.hex4
  (nth index (firstn ending (frontInput m)) 0%nat)
  (nth (index+1) (firstn ending (frontInput m)) 0%nat)
  (nth (index+2) (firstn ending (frontInput m)) 0%nat)
  (nth (index+3) (firstn ending (frontInput m)) 0%nat)).
Proof.
 intros End Index;rewrite front_hex4_scalar.
 rewrite front_input_word by lia.
 change(W 1)with(W(Z.of_nat 1));change(W 2)with(W(Z.of_nat 2));change(W 3)with(W(Z.of_nat 3)).
 rewrite !front_input_offset by lia;symmetry;apply source_hex_four.
Qed.
Print Assumptions front_hex4_source.
End AguaLFrontSourceHexRead.
