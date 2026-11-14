(** Exact UInt8 masks and UInt32 assembly in the pinned UTF8 library. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanUtf8ByteClass ScanFastHexWord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanUtf8Assembly.
Definition assemble2 w x := ScanFastHexWord.bor
  (ScanFastHexWord.shl(ScanUtf8ByteClass.and8 w 31)6)(ScanUtf8ByteClass.and8 x 63).
Definition assemble3 w x y := ScanFastHexWord.bor
  (ScanFastHexWord.bor(ScanFastHexWord.shl(ScanUtf8ByteClass.and8 w 15)12)
    (ScanFastHexWord.shl(ScanUtf8ByteClass.and8 x 63)6))(ScanUtf8ByteClass.and8 y 63).
Definition assemble4 w x y z := ScanFastHexWord.bor
  (ScanFastHexWord.bor(ScanFastHexWord.bor(ScanFastHexWord.shl(ScanUtf8ByteClass.and8 w 7)18)
    (ScanFastHexWord.shl(ScanUtf8ByteClass.and8 x 63)12))
    (ScanFastHexWord.shl(ScanUtf8ByteClass.and8 y 63)6))(ScanUtf8ByteClass.and8 z 63).

Theorem assemble2_exact w x : assemble2 w x=(Z.of_nat w mod 32)*64+Z.of_nat x mod 64.
Proof.
  unfold assemble2;rewrite ScanUtf8ByteClass.mask5,ScanUtf8ByteClass.mask6.
  pose proof(Z.mod_pos_bound(Z.of_nat w)32 ltac:(lia))as W.
  pose proof(Z.mod_pos_bound(Z.of_nat x)64 ltac:(lia))as X.
  rewrite ScanFastHexWord.shl_small by(unfold ScanFastHexWord.width;lia).
  rewrite ScanFastHexWord.bor_radix by(unfold ScanFastHexWord.width;lia);reflexivity.
Qed.
Theorem assemble3_exact w x y : assemble3 w x y=
  (Z.of_nat w mod 16)*4096+(Z.of_nat x mod 64)*64+Z.of_nat y mod 64.
Proof.
  unfold assemble3;rewrite ScanUtf8ByteClass.mask4,!ScanUtf8ByteClass.mask6.
  pose proof(Z.mod_pos_bound(Z.of_nat w)16 ltac:(lia))as W.
  pose proof(Z.mod_pos_bound(Z.of_nat x)64 ltac:(lia))as X.
  pose proof(Z.mod_pos_bound(Z.of_nat y)64 ltac:(lia))as Y.
  rewrite(ScanFastHexWord.shl_small _ 12),(ScanFastHexWord.shl_small _ 6)by(unfold ScanFastHexWord.width;lia).
  rewrite(ScanFastHexWord.bor_radix _ _ 12)by(unfold ScanFastHexWord.width;lia).
  replace((Z.of_nat w mod 16)*2^12+(Z.of_nat x mod 64)*2^6)
    with(((Z.of_nat w mod 16)*64+Z.of_nat x mod 64)*2^6)by ring.
  rewrite ScanFastHexWord.bor_radix by(unfold ScanFastHexWord.width;lia);ring.
Qed.
Theorem assemble4_exact w x y z : assemble4 w x y z=
  (Z.of_nat w mod 8)*262144+(Z.of_nat x mod 64)*4096+(Z.of_nat y mod 64)*64+Z.of_nat z mod 64.
Proof.
  unfold assemble4;rewrite ScanUtf8ByteClass.mask3,!ScanUtf8ByteClass.mask6.
  pose proof(Z.mod_pos_bound(Z.of_nat w)8 ltac:(lia))as W.
  pose proof(Z.mod_pos_bound(Z.of_nat x)64 ltac:(lia))as X.
  pose proof(Z.mod_pos_bound(Z.of_nat y)64 ltac:(lia))as Y.
  pose proof(Z.mod_pos_bound(Z.of_nat z)64 ltac:(lia))as Z.
  rewrite(ScanFastHexWord.shl_small _ 18),(ScanFastHexWord.shl_small _ 12),(ScanFastHexWord.shl_small _ 6)
    by(unfold ScanFastHexWord.width;lia).
  rewrite(ScanFastHexWord.bor_radix _ _ 18)by(unfold ScanFastHexWord.width;lia).
  replace((Z.of_nat w mod 8)*2^18+(Z.of_nat x mod 64)*2^12)
    with(((Z.of_nat w mod 8)*64+Z.of_nat x mod 64)*2^12)by ring.
  rewrite(ScanFastHexWord.bor_radix _ _ 12)by(unfold ScanFastHexWord.width;lia).
  replace(((Z.of_nat w mod 8)*64+Z.of_nat x mod 64)*2^12+(Z.of_nat y mod 64)*2^6)
    with((((Z.of_nat w mod 8)*64+Z.of_nat x mod 64)*64+Z.of_nat y mod 64)*2^6)by ring.
  rewrite ScanFastHexWord.bor_radix by(unfold ScanFastHexWord.width;lia);ring.
Qed.

Lemma block_mod value base modulus : 0<modulus -> base mod modulus=0 ->
  base<=value<base+modulus -> value mod modulus=value-base.
Proof.
  intros M B V;replace value with((value-base)+base)at 1 by lia.
  rewrite Z.add_mod by lia;rewrite B,Z.add_0_r,Z.mod_mod by lia.
  apply Z.mod_small;lia.
Qed.
End ScanUtf8Assembly.
Print Assumptions ScanUtf8Assembly.assemble2_exact.
Print Assumptions ScanUtf8Assembly.assemble3_exact.
Print Assumptions ScanUtf8Assembly.assemble4_exact.
