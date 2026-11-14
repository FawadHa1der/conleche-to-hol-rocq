(** Exact meeting point between the UInt32 indexed scanner and the actual
    UInt64 hexadecimal implementation: both implement the same scalar reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLFrontHexScalar AguaLFrontSourceHex
 Scan ScanCursor ScanFastHexWord ScanFastHexSlice.
Import AguaLFrontHexScalar AguaLFrontSourceHex.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIndexedHex.
Lemma indexed_hex3_scalar bytes index : ScanFastHexWord.hex3 bytes index=
 hexScalar3 (Z.of_nat(ScanCursor.byteAt bytes index))
 (Z.of_nat(ScanCursor.byteAt bytes(index+1))) (Z.of_nat(ScanCursor.byteAt bytes(index+2))).
Proof.
 unfold ScanFastHexWord.hex3;rewrite ScanFastHexSlice.pack3_refines.
 replace (index+1+1)%nat with(index+2)%nat by lia.
 unfold ScanFastHexSlice.listHex3,hexScalar3;rewrite <-!source_hex_digit.
 destruct(Scan.hexVal (ScanCursor.byteAt bytes index)),
 (Scan.hexVal (ScanCursor.byteAt bytes(index+1))),
 (Scan.hexVal (ScanCursor.byteAt bytes(index+2)));
 cbn[option_map];try reflexivity;rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul;reflexivity.
Qed.
Lemma indexed_hex4_scalar bytes index : ScanFastHexWord.hex4 bytes index=
 hexScalar4 (Z.of_nat(ScanCursor.byteAt bytes index))
 (Z.of_nat(ScanCursor.byteAt bytes(index+1))) (Z.of_nat(ScanCursor.byteAt bytes(index+2)))
 (Z.of_nat(ScanCursor.byteAt bytes(index+3))).
Proof.
 unfold ScanFastHexWord.hex4;rewrite ScanFastHexSlice.pack4_refines,source_hex_four.
 replace(index+1+1+1)%nat with(index+3)%nat by lia;
 replace(index+1+1)%nat with(index+2)%nat by lia;reflexivity.
Qed.
Print Assumptions indexed_hex4_scalar.
End AguaLFrontIndexedHex.
