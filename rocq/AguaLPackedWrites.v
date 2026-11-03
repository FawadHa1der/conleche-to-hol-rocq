(** Every packed 32-bit array update is represented by the actual four-byte
    store at base+4*index, preserving the adjacent half and every other word. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryPacked
  AguaL AguaLCompilerLoad AguaLArrayMemory AguaLArrayWrites.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryPacked
  AguaLCompilerLoad AguaLArrayMemory AguaLArrayWrites.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPackedWrites.
Lemma setHalf32_unsigned old i v : U (AguaL.setHalf32 old i v)=
  if Z.eqb (U i mod 2) 0 then U old/4294967296*4294967296+U v mod 4294967296
  else U v mod 4294967296*4294967296+U old mod 4294967296.
Proof.
  unfold AguaL.setHalf32; destruct (Z.eqb (U i mod 2) 0); rewrite U_W,Z.mod_small; try reflexivity;
    pose proof (lower_half_range v); pose proof (lower_half_range old); pose proof (upper_half_range old); unfold wordModulus; nia.
Qed.
Theorem half_store_other_word m bp i j v (high : bool) :
  8*Z.of_nat (Datatypes.S i)<=wordModulus -> 8*Z.of_nat (Datatypes.S j)<=wordModulus -> i<>j ->
  load 8 (store 4 m (offset (offset bp (8*i)) (if high then 4 else 0)) (U v)) (offset bp (8*j))=
  load 8 m (offset bp (8*j)).
Proof.
  intros I J Neq; apply load_ext; intros k K; apply store_outside; intros q Q Eq.
  rewrite (offset_add (offset bp (8*i)) (if high then 4 else 0) q) in Eq; apply (@array_words_disjoint bp i j I J Neq ((if high then 4 else 0)+q)%nat k);
    [destruct high; cbn; lia|exact K|symmetry; exact Eq].
Qed.
Theorem packed_array_write m xs bp i old v : 8*Z.of_nat (List.length xs)<=wordModulus ->
  WordsAt m xs bp -> AguaL.getZ xs (U i/2)=Some old ->
  WordsAt (store 4 m (W (U bp+4*U i)) (U v)) (AguaL.setZ xs (U i/2) (AguaL.setHalf32 old i v)) bp.
Proof.
  intros Fit Array Old; pose proof (@getZ_bound word xs (U i/2) old Old) as Index.
  pose proof (@word_array_read m xs bp (U i/2) old Array Old) as Read.
  pose proof (Z.div_mod (U i) 2 ltac:(lia)) as Div; pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia)) as Mod.
  rewrite setZ_nonnegative by lia; apply words_replace with (m:=m); [exact Array| |].
  - rewrite offset_word_index by lia; rewrite setHalf32_unsigned; destruct (Z.eqb (U i mod 2) 0) eqn:Even.
    + apply Z.eqb_eq in Even.
      replace (W (U bp+4*U i)) with (W (U bp+8*(U i/2))) by (f_equal; lia).
      apply store_low_half,Read.
    + apply Z.eqb_neq in Even; assert (Odd : U i mod 2=1) by lia.
      replace (W (U bp+4*U i)) with (offset (W (U bp+8*(U i/2))) 4).
      * apply store_high_half,Read.
      * unfold offset; rewrite U_W,W_add_mod; change (W (U bp+8*(U i/2)+4)=W (U bp+4*U i)); f_equal; lia.
  - intros j J Neq; destruct (Z.eqb (U i mod 2) 0) eqn:Even.
    + apply Z.eqb_eq in Even.
      replace (W (U bp+4*U i)) with (offset (offset bp (8*Z.to_nat (U i/2))) 0).
      * eapply (@half_store_other_word m bp (Z.to_nat (U i/2)) j v false); rewrite ?Nat2Z.inj_succ; lia.
      * rewrite offset_zero,offset_word_index by lia; f_equal; lia.
    + apply Z.eqb_neq in Even; assert (Odd : U i mod 2=1) by lia.
      replace (W (U bp+4*U i)) with (offset (offset bp (8*Z.to_nat (U i/2))) 4).
      * eapply (@half_store_other_word m bp (Z.to_nat (U i/2)) j v true); rewrite ?Nat2Z.inj_succ; lia.
      * rewrite offset_word_index by lia; unfold offset; rewrite U_W,W_add_mod; change (W (U bp+8*(U i/2)+4)=W (U bp+4*U i)); f_equal; lia.
Qed.
Print Assumptions packed_array_write.
End AguaLPackedWrites.
