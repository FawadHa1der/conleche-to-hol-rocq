(** Exact byte, word and half-word emitted store footprints inhabit their
    source array under the actual source bounds test. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaL AguaLHeapView AguaLStoreSuffix AguaLHeapWrites
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalArrayRegions.
Import X64Words X64 X64Memory X64Frames AguaLHeapView AguaLStoreSuffix AguaLHeapWrites
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalArrayRegions.
Set Implicit Arguments.
Module AguaLPhysicalStoreRegions.
Lemma physical_scaled_target base j n : (Z.of_nat base<wordModulus)%Z ->
  W (U (address base)+Z.of_nat n*U j)=address (base+n*Z.to_nat (U j)).
Proof.
  intro Bound; rewrite address_value by exact Bound; unfold address; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by (pose proof (U_range j); lia); reflexivity.
Qed.
Theorem physical_byte_store_addresses G m d a j : LayoutOk G -> MemRel G m (dmem d) -> dom8 (layoutTable G) a=true ->
  (U j<Z.of_nat (List.length (AguaL.bytes m a)))%Z ->
  ArrayAddresses G (pos8 (layoutTable G) a) (region (targetWord ByteStore (byteBase (layoutWorld G) a) j) 1).
Proof.
  intros L M Dom J; rewrite (mem_size8 M a Dom) in J; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
  pose proof (@layout_byte_end G (pos8 (layoutTable G) a) L P) as End.
  rewrite target_byte; cbn [layoutWorld byteBase]; replace (U (address (arrayAddress G (pos8 (layoutTable G) a)))+U j)%Z
    with (U (address (arrayAddress G (pos8 (layoutTable G) a)))+Z.of_nat 1*U j)%Z by ring.
  rewrite physical_scaled_target by lia; rewrite Nat.mul_1_l.
  apply byte_write_addresses; [exact L|exact P|apply Nat2Z.inj_lt; rewrite Z2Nat.id by (pose proof (U_range j); lia); exact J].
Qed.
Theorem physical_word_store_addresses G m d a j : LayoutOk G -> MemRel G m (dmem d) -> dom64 (layoutTable G) a=true ->
  (U j<Z.of_nat (List.length (AguaL.words m a)))%Z ->
  ArrayAddresses G (pos64 (layoutTable G) a) (region (targetWord WordStore (wordBase (layoutWorld G) a) j) 8).
Proof.
  intros L M Dom J; rewrite (mem_size64 M a Dom) in J; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo P].
  pose proof (@layout_word_end G (pos64 (layoutTable G) a) L Lo P) as End.
  rewrite target_word,declared_word_base by exact Dom; change (ArrayAddresses G (pos64 (layoutTable G) a)
    (region (W (U (address (arrayAddress G (pos64 (layoutTable G) a)))+Z.of_nat 8*U j)) 8)).
  rewrite physical_scaled_target by lia; apply word_write_addresses; [exact L|exact Lo|exact P|].
  apply Nat2Z.inj_lt; rewrite Z2Nat.id by (pose proof (U_range j); lia); exact J.
Qed.
Theorem physical_packed_store_addresses G m d a j : LayoutOk G -> MemRel G m (dmem d) -> dom64 (layoutTable G) a=true ->
  (U j<2*Z.of_nat (List.length (AguaL.words m a)))%Z ->
  ArrayAddresses G (pos64 (layoutTable G) a) (region (targetWord PackedStore (wordBase (layoutWorld G) a) j) 4).
Proof.
  intros L M Dom J; rewrite (mem_size64 M a Dom) in J; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo P].
  pose proof (@layout_word_end G (pos64 (layoutTable G) a) L Lo P) as End.
  rewrite target_packed,declared_word_base by exact Dom; change (ArrayAddresses G (pos64 (layoutTable G) a)
    (region (W (U (address (arrayAddress G (pos64 (layoutTable G) a)))+Z.of_nat 4*U j)) 4)).
  rewrite physical_scaled_target by lia; apply packed_write_addresses; [exact L|exact Lo|exact P|].
  apply Nat2Z.inj_lt; rewrite Nat2Z.inj_mul,Z2Nat.id by (pose proof (U_range j); lia); exact J.
Qed.
Print Assumptions physical_byte_store_addresses.
Print Assumptions physical_word_store_addresses.
Print Assumptions physical_packed_store_addresses.
End AguaLPhysicalStoreRegions.
