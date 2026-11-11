(** Bit operations used by the actual arena handle readers. All reductions
    below are proved for the finite 64-bit word semantics. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin.
Import X64Words X64CompilerBin.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleBitOps.
Local Opaque U W.
Lemma word_constant_value n : 0<=n<wordModulus -> U (W n)=n.
Proof. intros H; rewrite U_W; now apply Z.mod_small. Qed.
Lemma word_shift_value a n : 0<=n<64 ->
  U (evalBin BShr a (W n))=U a/2^n.
Proof.
  intros N; unfold evalBin.
  rewrite (word_constant_value n) by (unfold wordModulus; lia).
  rewrite Z.mod_small by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite U_W; apply Z.mod_small.
  pose proof (U_range a) as A.
  assert (P:0<2^n) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|].
  unfold wordModulus in *; nia.
Qed.
Lemma word_and_ones a n : 0<=n -> 0<=Z.ones n<wordModulus ->
  evalBin BAnd a (W (Z.ones n))=W (U a mod 2^n).
Proof.
  intros N R; unfold evalBin; rewrite (word_constant_value (Z.ones n)) by exact R.
  now rewrite Z.land_ones by exact N.
Qed.
Lemma land_single_clear a n : Z.testbit a n=false -> Z.land a (2^n)=0.
Proof.
  intros A; apply Z.bits_inj; intro k.
  rewrite Z.land_spec,Z.bits_0.
  destruct (Z.eq_dec n k) as [E|E].
  - subst k; rewrite A; reflexivity.
  - rewrite Z.pow2_bits_false by exact E; apply Bool.andb_false_r.
Qed.
Lemma index_mask_clear a : (a/1073741824) mod 2=0 ->
  Z.land a 1140850687=a mod 67108864.
Proof.
  intros H.
  change (Z.land a (Z.lor (Z.ones 26) (2^30))=a mod 2^26).
  rewrite Z.land_lor_distr_r,Z.land_ones by lia.
  rewrite land_single_clear, Z.lor_0_r; [reflexivity|].
  apply Z.testbit_false; [lia|exact H].
Qed.
Print Assumptions word_shift_value.
Print Assumptions index_mask_clear.
End AguaLArenaHandleBitOps.
