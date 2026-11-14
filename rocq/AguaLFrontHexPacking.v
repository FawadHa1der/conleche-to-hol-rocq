(** No-carry binary packing for the actual hexadecimal word assembly. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps ScalarBitPacking.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps ScalarBitPacking.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexPacking.
Local Opaque word U W.
Lemma front_shift_left a n : 0<=n<64 -> U a*2^n<wordModulus ->
  U(evalBin BShl a (W n))=U a*2^n.
Proof.
  intros Shift Bound;cbn [evalBin];rewrite (word_constant_value n) by (unfold wordModulus;lia).
  rewrite Z.mod_small by lia;rewrite Z.shiftl_mul_pow2 by lia.
  rewrite U_W;apply Z.mod_small;pose proof(U_range a);
    pose proof(Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia));nia.
Qed.
Lemma front_or_arithmetic a b high shift : U a=high*2^shift ->
  0<=shift -> U b<2^shift -> U a+U b<wordModulus ->
  U(evalBin BOr a b)=U a+U b.
Proof.
  intros A Shift B Bound;cbn [evalBin];rewrite U_W,A,radix_or by (pose proof(U_range b);lia).
  apply Z.mod_small;pose proof(U_range a);pose proof(U_range b);lia.
Qed.
Print Assumptions front_or_arithmetic.
End AguaLFrontHexPacking.
