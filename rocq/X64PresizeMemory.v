(** One successful presize guard licenses exactly one eight-byte write.
    The other word arrays, input and pins, descriptors, globals and ROM
    keep their contents. The same proof applies to each declared slot. *)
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
Module X64PresizeMemory.
Local Opaque presizeGate.

Definition headerWrite G d a v :=
  setMem d (store 8 (dmem d) (headerBase G a) (U v)).

Lemma header_region G m d a :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (0 < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  ArrayAddresses G (pos64 (layoutTable G) (AguaL.tier0 a)) (region (headerBase G a) 8).
Proof.
  intros L M Dom Nonempty.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  rewrite (mem_size64 M _ Dom) in Nonempty.
  pose proof (@word_write_addresses G _ 0 L Low High Nonempty) as Region.
  rewrite Nat.mul_0_r, Nat.add_0_r in Region. exact Region.
Qed.

Lemma presize_region G m d a len base n :
  LayoutOk G -> MemRel G m (dmem d) -> PresizeSlot G a len base ->
  presizeOK m a n = true ->
  ArrayAddresses G (pos64 (layoutTable G) (AguaL.tier0 a)) (region (headerBase G a) 8).
Proof.
  intros L M Slot OK. unfold presizeOK in OK. apply andb_true_iff in OK as [Gate _].
  exact (header_region G m d a L M (slot_dom _ _ _ _ Slot) (presize_nonempty m a n Gate)).
Qed.

Lemma header_frame G d a v :
  Frame (region (headerBase G a) 8) d (headerWrite G d a v).
Proof. apply frame_store. Qed.

Lemma header_words G m d a v :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (0 < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  WordsAt (dmem (headerWrite G d a v))
    (AguaL.words (AguaL.set64 m (AguaL.tier0 a) (W 0) v) (AguaL.tier0 a))
    (headerBase G a).
Proof.
  intros L M Dom Nonempty.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  assert (Fit : 8 * Z.of_nat (List.length (AguaL.words m (AguaL.tier0 a))) <= wordModulus).
  { rewrite (mem_size64 M _ Dom). pose proof (@layout_word_end G _ L Low High). lia. }
  assert (Old : WordsAt (dmem d) (AguaL.words m (AguaL.tier0 a)) (headerBase G a)).
  { intros j w At. unfold headerBase. rewrite address_offset. exact (mem_get64 M _ Dom j At). }
  pose proof (@words_setAt _ _ _ 0 v Fit Nonempty Old) as New.
  change (WordsAt (store 8 (dmem d) (offset (headerBase G a) 0) (U v))
    (setAt (AguaL.words m (AguaL.tier0 a)) 0 v) (headerBase G a)) in New.
  rewrite offset_zero, <- setZ_nat in New.
  cbn [AguaL.set64 AguaL.words]. rewrite tierEq_self. exact New.
Qed.

Theorem header_memory G m d a v :
  LayoutOk G -> MemRel G m (dmem d) ->
  dom64 (layoutTable G) (AguaL.tier0 a) = true ->
  (0 < List.length (AguaL.words m (AguaL.tier0 a)))%nat ->
  MemRel G (AguaL.set64 m (AguaL.tier0 a) (W 0) v) (dmem (headerWrite G d a v)).
Proof.
  intros L M Dom Nonempty.
  destruct (@table_pos64_bounds _ _ Dom) as [Low High].
  pose proof (header_region G m d a L M Dom Nonempty) as Arr.
  pose proof (header_frame G d a v) as F.
  pose proof (set64_heap_update m (AguaL.tier0 a) (W 0) v) as Source.
  assert (P : Pres G 0 (dmem d) (dmem (headerWrite G d a v))).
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
      pose proof (header_words G m d a v L M Dom Nonempty i value At) as Read.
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

Theorem presize_store G m d a len base n :
  LayoutOk G -> MemRel G m (dmem d) -> PresizeSlot G a len base ->
  presizeOK m a n = true ->
  (exists old, load 8 (dmem d) (headerBase G a) = Some old) /\
  MemRel G (presizeMem m a n)
    (store 8 (dmem d) (headerBase G a) (U (evalBin BSub n (W 8)))).
Proof.
  intros L M Slot OK. unfold presizeMem. rewrite OK.
  unfold presizeOK in OK. apply andb_true_iff in OK as [Gate _]. split.
  - exact (presize_owned G m d a len base n M Slot Gate).
  - exact (header_memory G m d a (evalBin BSub n (W 8)) L M
      (slot_dom _ _ _ _ Slot) (presize_nonempty m a n Gate)).
Qed.

Lemma presize_outside G m d a len base n q :
  LayoutOk G -> MemRel G m (dmem d) -> PresizeSlot G a len base ->
  presizeOK m a n = true ->
  ~ InArray G (pos64 (layoutTable G) (AguaL.tier0 a)) (Z.to_nat (U q)) ->
  store 8 (dmem d) (headerBase G a) (U (evalBin BSub n (W 8))) q = dmem d q.
Proof.
  intros L M Slot OK Outside.
  apply (frame_memory (header_frame G d a (evalBin BSub n (W 8)))).
  intro Hit. exact (Outside (presize_region G m d a len base n L M Slot OK q Hit)).
Qed.

(** Only the ABI layout situates the word arrays inside the caller's
    region. The two byte buffers can be outside that region. *)
Lemma presize_inside t start size ip ni pp np a len base x :
  abiTabOk t = true -> AbiGeom t start size ip ni pp np ->
  let G := abiLayout t start ip ni pp np in
  PresizeSlot G a len base ->
  InArray G (pos64 (layoutTable G) (AguaL.tier0 a)) x ->
  (start <= x < start + size)%nat.
Proof.
  intros Check Geometry G Slot Cell.
  pose proof (slot_dom _ _ _ _ Slot) as Dom.
  change (dom64 t (AguaL.tier0 a) = true) in Dom.
  destruct (@table_pos64_bounds t _ Dom) as [Low High].
  pose proof (proj1 (@abi_table_checked t Check)) as Count.
  apply (@abi_word_inside_region t start size ip ni pp np (pos64 t (AguaL.tier0 a)) x
    Check Geometry ltac:(lia) High).
  exact (proj2 (@word_array_iff G (pos64 t (AguaL.tier0 a)) x Low) Cell).
Qed.

End X64PresizeMemory.
Print Assumptions X64PresizeMemory.header_memory.
Print Assumptions X64PresizeMemory.presize_store.
Print Assumptions X64PresizeMemory.presize_outside.
Print Assumptions X64PresizeMemory.presize_inside.
