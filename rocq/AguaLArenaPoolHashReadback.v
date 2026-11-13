(** The finite source pool hash is the FNV fold of the exact physical words,
    so equal raw name components give the same source fingerprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolReadback AguaLArenaNamePoolBytes.
Unset Implicit Arguments.
Module AguaLArenaPoolHashReadback.
Theorem pool_hash_fuel_words n m o i h : poolHashFuel n m o i h=fold_left poolHashStep (poolWordsFrom n m o i) h.
Proof. revert i h; induction n as [|n IH]; intros i h; [reflexivity|cbn [poolHashFuel poolWordsFrom fold_left];apply IH]. Qed.
Theorem pool_hash_words m o l : poolHash m o l=fold_left poolHashStep (poolWords m o l) fnvSeed.
Proof. unfold poolHash,poolHashFrom; change (U (W 0)) with 0%Z; rewrite Z.sub_0_r; apply pool_hash_fuel_words. Qed.
Theorem pool_hash_equal_bytes m a b l : namePoolBytes m a l=namePoolBytes m b l -> poolHash m a l=poolHash m b l.
Proof. rewrite !name_pool_bytes_words; intro Equal; apply nat_words_injective in Equal; now rewrite !pool_hash_words,Equal. Qed.
Print Assumptions pool_hash_equal_bytes.
End AguaLArenaPoolHashReadback.
