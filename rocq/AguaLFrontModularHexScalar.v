(** UInt32 hexadecimal assembly with exact modular cursor reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLFrontHexScalar AguaLFrontSourceHex AguaLFrontModularOffset
 Scan ScanCursor ScanFastHexWord ScanFastHexSlice ScanFastHexIndexWord.
Import AguaLFrontHexScalar AguaLFrontSourceHex AguaLFrontModularOffset.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontModularHexScalar.
Lemma indexed_word_hex3_scalar width bytes index : (0<width)%nat ->
 ScanFastHexIndexWord.hex3 width bytes index=
 hexScalar3 (Z.of_nat(ScanCursor.byteAt bytes index))
 (Z.of_nat(ScanCursor.byteAt bytes((index+1)mod width)))
 (Z.of_nat(ScanCursor.byteAt bytes((index+2)mod width))).
Proof.
 intro Width;unfold ScanFastHexIndexWord.hex3;rewrite ScanFastHexSlice.pack3_refines.
 rewrite modular_add by exact Width;replace(index+1+1)%nat with(index+2)%nat by lia.
 unfold ScanFastHexSlice.listHex3,hexScalar3;rewrite <-!source_hex_digit.
 destruct(Scan.hexVal(ScanCursor.byteAt bytes index)),
 (Scan.hexVal(ScanCursor.byteAt bytes((index+1)mod width))),
 (Scan.hexVal(ScanCursor.byteAt bytes((index+2)mod width)));
 cbn[option_map];try reflexivity;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;reflexivity.
Qed.
Lemma indexed_word_hex4_scalar width bytes index : (0<width)%nat ->
 ScanFastHexIndexWord.hex4 width bytes index=
 hexScalar4 (Z.of_nat(ScanCursor.byteAt bytes index))
 (Z.of_nat(ScanCursor.byteAt bytes((index+1)mod width)))
 (Z.of_nat(ScanCursor.byteAt bytes((index+2)mod width)))
 (Z.of_nat(ScanCursor.byteAt bytes((index+3)mod width))).
Proof.
 intro Width;unfold ScanFastHexIndexWord.hex4;rewrite ScanFastHexSlice.pack4_refines,source_hex_four.
 rewrite !modular_add by exact Width.
 replace(index+1+1+1)%nat with(index+3)%nat by lia;
 replace(index+1+1)%nat with(index+2)%nat by lia;reflexivity.
Qed.
Print Assumptions indexed_word_hex4_scalar.
End AguaLFrontModularHexScalar.
