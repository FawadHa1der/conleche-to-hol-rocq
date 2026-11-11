(** A finite zeroing interval records every observable word, byte, global and
    array length.  Composition does not assume functional extensionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaGrowZeroCode
  AguaLArenaGrowZeroMemory AguaLArenaGrowZeroRange.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaGrowZeroCode
  AguaLArenaGrowZeroMemory AguaLArenaGrowZeroRange.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroEffect.
Local Opaque U W add.
Definition inRange lo hi q := (lo<=?U q) && (U q<?hi).
Record ZeroRange a m m' lo hi : Prop := {
  zero_range_bytes : forall b,bytes m' b=bytes m b;
  zero_range_globals : forall g,globals m' g=globals m g;
  zero_range_sizes : forall b,List.length (words m' b)=List.length (words m b);
  zero_range_words : forall b q,readWord m' b q=
    if tierEq b a && inRange lo hi q then W 0 else readWord m b q
}.
Lemma in_range_empty lo q : inRange lo lo q=false.
Proof.
  unfold inRange; destruct (lo<=?U q) eqn:E; [apply Z.leb_le in E; rewrite (proj2 (Z.ltb_ge _ _) E)|]; reflexivity.
Qed.
Lemma in_range_join lo mid hi q : lo<=mid -> mid<=hi ->
  inRange lo hi q=inRange lo mid q || inRange mid hi q.
Proof.
  intros Low High; apply eq_true_iff_eq; unfold inRange.
  rewrite orb_true_iff,!andb_true_iff,!Z.leb_le,!Z.ltb_lt; lia.
Qed.
Theorem zero_range_empty a m lo : ZeroRange a m m lo lo.
Proof. constructor; intros; try reflexivity; rewrite in_range_empty,andb_false_r; reflexivity. Qed.
Theorem zero_range_compose a m m' m'' lo mid hi : lo<=mid -> mid<=hi ->
  ZeroRange a m m' lo mid -> ZeroRange a m' m'' mid hi -> ZeroRange a m m'' lo hi.
Proof.
  intros Low High [Bytes Globals Sizes Reads] [Bytes' Globals' Sizes' Reads']; constructor; intros.
  - now rewrite Bytes',Bytes.
  - now rewrite Globals',Globals.
  - now rewrite Sizes',Sizes.
  - rewrite Reads',Reads,(in_range_join lo mid hi q Low High).
    destruct (tierEq b a),(inRange lo mid q),(inRange mid hi q); reflexivity.
Qed.
Theorem zero_block_effect sa m t x :
  U x+8<=wordModulus -> U x+8<=Z.of_nat (List.length (words m (tierA sa t))) ->
  ZeroRange (tierA sa t) m (zeroStoresMem sa m t x zeroOffsets) (U x) (U x+8).
Proof.
  intros Wrap Room; constructor; intros.
  - apply zero_stores_bytes.
  - apply zero_stores_globals.
  - apply zero_stores_size.
  - rewrite zero_stores_read.
    + change zeroOffsets with (seq 0 8); rewrite zero_hits_range by exact Wrap; reflexivity.
    + intros n Inside; change (In n (seq 0 8)) in Inside; apply in_seq in Inside.
      unfold bound; apply Z.ltb_lt; rewrite zero_address_value by lia; lia.
Qed.
Print Assumptions zero_block_effect.
End AguaLArenaGrowZeroEffect.
