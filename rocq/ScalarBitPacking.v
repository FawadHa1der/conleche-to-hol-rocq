(** Carry-free assembly of non-overlapping unsigned bit fields. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScalarBitPacking.
Lemma radix_disjoint high low shift : 0<=shift -> 0<=low<2^shift ->
  Z.land low (Z.shiftl high shift)=0.
Proof.
  intros Shift Low;apply Z.bits_inj';intros bit Bit;rewrite Z.land_spec,Z.bits_0.
  destruct(Z_lt_ge_dec bit shift).
  - rewrite Z.shiftl_spec_low by lia;apply andb_false_r.
  - assert(Mod:low mod 2^shift=low) by (apply Z.mod_small;exact Low).
    rewrite <-Mod,Z.mod_pow2_bits_high by lia;reflexivity.
Qed.
Lemma radix_or high low shift : 0<=shift -> 0<=low<2^shift ->
  Z.lor (high*2^shift) low=high*2^shift+low.
Proof.
  intros Shift Low;rewrite Z.lor_comm.
  rewrite <-Z.shiftl_mul_pow2 by lia.
  rewrite <-Z.lxor_lor,<-Z.add_nocarry_lxor by (apply radix_disjoint;assumption).
  rewrite Z.shiftl_mul_pow2 by lia;ring.
Qed.
End ScalarBitPacking.
Print Assumptions ScalarBitPacking.radix_or.
