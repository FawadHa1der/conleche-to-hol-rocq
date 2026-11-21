(** Physical poolWords and pointwise limb slices are equivalent observations.
    They provide a direct bridge to the full-memory literal reader. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontUniversePutValues AguaLFrontNatMadSlice.
Import ListNotations X64Words AguaLArenaPool AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLFrontUniversePutValues AguaLFrontNatMadSlice.
Unset Implicit Arguments.
Module AguaLFrontNatPoolSlice.
Local Opaque U W add poolRead.
Theorem pool_words_from_nth n m offset first:forall j,(j<n)%nat->
 nth j(poolWordsFrom n m offset(W(Z.of_nat first)))(W 0)=poolRead m(add offset(W(Z.of_nat(first+j)))).
Proof.
 intros j Inside;rewrite pool_words_sequence.
 rewrite(nth_indep _ _ (poolRead m(add offset(W(Z.of_nat 0)))))by(rewrite length_map,length_seq;exact Inside).
 rewrite(map_nth(fun k=>poolRead m(add offset(W(Z.of_nat k))))(seq first n)0%nat j).
 rewrite seq_nth by exact Inside;reflexivity.
Qed.
Theorem pool_words_slice m offset length:PoolLimbSlice m offset 0(poolWords m offset length).
Proof.
 intros j Inside;rewrite pool_words_length in Inside;unfold poolWords;change(W 0)with(W(Z.of_nat 0)).
 symmetry;exact(pool_words_from_nth _ _ _ _ _ Inside).
Qed.
Theorem pool_slice_words m offset length xs:U length=Z.of_nat(List.length xs)->PoolLimbSlice m offset 0 xs->poolWords m offset length=xs.
Proof.
 intros Length Slice;apply pool_values_words;[exact Length|intros j Inside;exact(Slice j Inside)].
Qed.
End AguaLFrontNatPoolSlice.
Print Assumptions AguaLFrontNatPoolSlice.pool_words_slice.
Print Assumptions AguaLFrontNatPoolSlice.pool_slice_words.
