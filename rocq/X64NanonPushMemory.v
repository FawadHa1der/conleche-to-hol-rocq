(** Arbitrary in-bounds word indices, generalizing the single header
    write in X64PresizeMemory. Each write preserves the physical heap
    relation and is confined to the addressed word array. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CompilerBin AguaL AguaLBceFacts AguaLBceState
  AguaLArrayMemory AguaLArrayWrites AguaLHeapWrites AguaLHeapUpdateDomains
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLPhysicalArrayRegions AguaLPhysicalArraySafety
  AguaLPhysicalArrayRest AguaLProtectedMemory AguaLPhysicalDescriptorPost
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiSeparation AguaLConsPresize X64PresizeReads.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64MemoryOwnership
  X64CompilerBin AguaLBceFacts AguaLBceState AguaLArrayMemory AguaLArrayWrites
  AguaLHeapWrites AguaLHeapUpdateDomains AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalArrayRegions
  AguaLPhysicalArraySafety AguaLPhysicalArrayRest AguaLProtectedMemory
  AguaLPhysicalDescriptorPost AguaLAbiLayout AguaLAbiGeometry AguaLAbiSeparation
  AguaLConsPresize X64PresizeReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64NanonPushMemory.

Definition cell G a k := offset (headerBase G a) (8*k).
Definition heapWrite G d a k v :=
  setMem d (store 8 (dmem d) (cell G a k) (U v)).

Lemma cell_region G m d a k :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (k < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  ArrayAddresses G (pos64 (layoutTable G) (AguaL.tier0 a)) (region (cell G a k) 8).
Proof.
  intros L M Dom Inside.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  rewrite (mem_size64 M _ Dom) in Inside.
  unfold cell, headerBase. rewrite address_offset.
  exact (@word_write_addresses G _ k L Low High Inside).
Qed.

Lemma cell_owned G m d a k :
  MemRel G m (dmem d) -> dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (k < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  exists old, load 8 (dmem d) (cell G a k) = Some old.
Proof.
  intros M Dom Inside. apply nth_error_Some in Inside.
  destruct (nth_error (AguaL.words m (AguaL.tier0 a)) k) as [old|] eqn:Read;
    [|contradiction]. exists (U old). unfold cell, headerBase.
  rewrite address_offset. exact (mem_get64 M _ Dom k Read).
Qed.

Lemma cell_frame G d a k v :
  Frame (region (cell G a k) 8) d (heapWrite G d a k v).
Proof. apply frame_store. Qed.

Lemma cell_words G m d a k v :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (k < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  WordsAt (dmem (heapWrite G d a k v))
    (AguaL.words (AguaL.set64 m (AguaL.tier0 a) (address k) v) (AguaL.tier0 a))
    (headerBase G a).
Proof.
  intros L M Dom Inside.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  assert (Fit : 8 * Z.of_nat (List.length (AguaL.words m (AguaL.tier0 a))) <= wordModulus).
  { rewrite (mem_size64 M _ Dom). pose proof (@layout_word_end G _ L Low High). lia. }
  assert (Old : WordsAt (dmem d) (AguaL.words m (AguaL.tier0 a)) (headerBase G a)).
  { intros j w At. unfold headerBase. rewrite address_offset. exact (mem_get64 M _ Dom j At). }
  pose proof (@words_setAt _ _ _ k v Fit Inside Old) as New.
  assert (Bound : Z.of_nat k < wordModulus) by (unfold wordModulus in *; lia).
  cbn [AguaL.set64 AguaL.words]. rewrite tierEq_self, (@address_value k Bound), setZ_nat.
  exact New.
Qed.

Theorem cell_memory G m d a k v :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (k < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  MemRel G (AguaL.set64 m (AguaL.tier0 a) (address k) v) (dmem (heapWrite G d a k v)).
Proof.
  intros L M Dom Inside.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  pose proof (cell_region G m d a k L M Dom Inside) as Arr.
  pose proof (cell_frame G d a k v) as F.
  pose proof (set64_heap_update m (AguaL.tier0 a) (address k) v) as Source.
  assert (P : Pres G 0 (dmem d) (dmem (heapWrite G d a k v))).
  { eapply pres_of_memory_frame; [apply store_ownership|exact F|].
    intros q Hit. exact (@array_addresses_writable G _ _ 0 q High Arr Hit). }
  constructor.
  - exact (mem_size8 M).
  - intros b B. rewrite size_set64. exact (mem_size64 M b B).
  - intros b B i value At. rewrite (word_update_bytes Source b) in At.
    rewrite (frame_memory F); [exact (mem_get8 M b B i At)|].
    pose proof (@table_pos8_bounds _ _ B) as Byte.
    assert (I : (i < arraySize G (pos8 (layoutTable G) b))%nat).
    { rewrite <- (mem_size8 M b B). apply nth_error_Some. rewrite At. discriminate. }
    eapply array_addresses_other_safe with (q:=pos8 (layoutTable G) b);
      [exact L|exact High|lia|lia|exact Arr|].
    apply byte_array_iff; [exact Byte|unfold InByteArray; lia].
  - intros b B i value At. destruct (AguaL.tierEq b (AguaL.tier0 a)) eqn:Equal.
    + apply tierEq_eq in Equal. subst b.
      pose proof (cell_words G m d a k v L M Dom Inside i value At) as Read.
      unfold headerBase in Read. rewrite address_offset in Read. exact Read.
    + assert (Other : b <> AguaL.tier0 a).
      { intro Eq. subst b. rewrite tierEq_self in Equal. discriminate. }
      rewrite (word_update_other Source Other) in At.
      rewrite (@frame_load _ _ _ _ 8 F); [exact (mem_get64 M b B i At)|].
      destruct (@table_pos64_bounds _ _ B) as [Lo Hi].
      assert (I : (i < arraySize G (pos64 (layoutTable G) b))%nat).
      { rewrite <- (mem_size64 M b B). apply nth_error_Some. rewrite At. discriminate. }
      intros j J. rewrite address_offset.
      eapply array_addresses_other_safe with (q:=pos64 (layoutTable G) b);
        [exact L|exact High|exact Hi| |exact Arr|].
      * eapply distinct_word_positions; [exact Dom|exact B|congruence].
      * apply word_array_iff; [exact Lo|unfold InWordArray; lia].
  - rewrite (@limit_preserved G 0 _ _ L P ltac:(lia)). exact (mem_limit M).
  - intros p H. rewrite (@base_preserved G 0 _ _ p L P ltac:(lia) H). exact (mem_base M H).
  - intros p H. rewrite (@length_preserved G 0 _ _ p L P ltac:(lia) H). exact (mem_length M H).
  - intros p H J. rewrite (@halves_preserved G 0 _ _ p L P ltac:(lia) J).
    exact (mem_halves M H J).
  - intros i value At. rewrite (frame_memory F); [exact (mem_rom M i At)|].
    eapply array_addresses_table_safe; [exact L|exact High|exact Arr|].
    apply rom_byte_table, nth_error_Some. rewrite At. discriminate.
  - intros x X. apply (pres_grows P), (mem_stack M), X.
  - intros x X. apply (pres_grows P), (mem_result M), X.
  - intros g H. rewrite (@frame_load _ _ _ _ 8 F); [exact (mem_global M H)|].
    eapply array_table_word_safe; [exact L|exact High|exact Arr|].
    intros i I. apply global_in_table, global_cell; assumption.
Qed.

End X64NanonPushMemory.
