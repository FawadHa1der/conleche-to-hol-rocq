(** The actual 32-byte tag table, including the sixteen wide-handle entries.
    The narrow-reader theorem uses the real byte lookup, not a tag oracle. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory
  AguaLArenaHandleWords AguaLArenaLevelColumnCode AguaLArenaHandleNarrowRead.
Import ListNotations X64Words AguaL AguaLArenaMemory
  AguaLArenaHandleWords AguaLArenaLevelColumnCode AguaLArenaHandleNarrowRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaHandleTagTable.
Definition arenaTagTable : list byte :=
  [B 0;B 1;B 2;B 3;B 4;B 5;B 6;B 7;B 8;B 9;B 10;B 11;B 12;B 13;B 14;B 15;
   B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4;B 4].
Lemma tag_table_narrow_nat n : (n<16)%nat ->
  nth_error arenaTagTable n=Some (B (Z.of_nat n)).
Proof.
  intros N; do 16 (destruct n as [|n]; [reflexivity|]); lia.
Qed.
Local Opaque U W B UB.
Lemma tag_table_narrow_word g : U g<16 ->
  W (UB (getD (B 0) arenaTagTable (U g)))=g.
Proof.
  intros G; unfold getD; rewrite getZ_word.
  rewrite tag_table_narrow_nat by (pose proof (U_range g); lia).
  rewrite UB_B,Z2Nat.id by exact (proj1 (U_range g)).
  rewrite Z.mod_small by (pose proof (U_range g); lia); apply W_U.
Qed.
Theorem narrow_tag_reader g t i : U g<16 -> U t<2 -> U i<67108864 ->
  handleTagWord arenaTagTable (AguaLArenaHandleWords.narrowWord g t i)=g.
Proof.
  intros G T I; unfold handleTagWord; rewrite narrow_tag_selector by assumption.
  now apply tag_table_narrow_word.
Qed.
Print Assumptions narrow_tag_reader.
End AguaLArenaHandleTagTable.
