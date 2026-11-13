(** The string cons fingerprint is determined by the actual raw component
    and prefix, independently of the physical location of its pool slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolReadback
  AguaLArenaPoolHashReadback AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaLArenaGrowHash AguaLArenaPoolHash AguaLArenaPoolReadback
  AguaLArenaPoolHashReadback AguaLArenaNamePoolBytes.
Unset Implicit Arguments.
Module AguaLArenaNameStringHash.
Definition wordOfNat n := W (Z.of_nat n).
Definition nameStringHash pre component := poolHashStep
  (fold_left poolHashStep (map wordOfNat component) fnvSeed) pre.
Lemma word_of_nat_word w : wordOfNat (natWord w)=w.
Proof. unfold wordOfNat,natWord; rewrite Z2Nat.id by (pose proof (U_range w);lia); apply W_U. Qed.
Theorem name_pool_component_words m o l : map wordOfNat (namePoolBytes m o l)=poolWords m o l.
Proof.
  rewrite name_pool_bytes_words,map_map; rewrite <- (map_id (poolWords m o l)) at 2.
  apply map_ext; intro w; apply word_of_nat_word.
Qed.
Theorem name_string_hash_slice m pre o l : nameStringHash pre (namePoolBytes m o l)=poolHashStep (poolHash m o l) pre.
Proof. unfold nameStringHash; rewrite name_pool_component_words,pool_hash_words; reflexivity. Qed.
Print Assumptions name_string_hash_slice.
End AguaLArenaNameStringHash.
