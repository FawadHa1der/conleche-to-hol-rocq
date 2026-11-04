(** Temporary/local-only machine writes preserve the full upstream MemRel,
    including the stack limit, every positional descriptor, mapped stack,
    result area, and globals, not just observations used by one expression. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64Ownership
  AguaL AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalSeparation.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64Ownership
  AguaLTable AguaLTableFacts AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalSeparation.
Set Implicit Arguments.
Module AguaLPhysicalMemoryFrame.
Theorem physical_memory_frame G m d u A : LayoutOk G -> MemRel G m (dmem d) -> StackAddresses G A ->
  Frame A d u -> Keeps d u -> MemRel G m (dmem u).
Proof.
  intros L M St F K; constructor.
  - exact (mem_size8 M).
  - exact (mem_size64 M).
  - intros a Dom i value At; rewrite (frame_memory F); [exact (mem_get8 M a Dom i At)|].
    assert (I : (i<arraySize G (pos8 (layoutTable G) a))%nat).
    { rewrite <-(mem_size8 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    apply stack_safe_array with (G:=G); [exact L|exact St|apply byte_cell_array; assumption|apply byte_cell_bound; assumption].
  - intros a Dom i value At; rewrite (@frame_load A d u _ 8 F); [exact (mem_get64 M a Dom i At)|].
    assert (I : (i<arraySize G (pos64 (layoutTable G) a))%nat).
    { rewrite <-(mem_size64 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
    intros j J; rewrite address_offset; apply stack_safe_array with (G:=G);
      [exact L|exact St|apply word_cell_array; assumption|apply word_cell_bound; assumption].
  - rewrite (@frame_load A d u _ 8 F); [exact (mem_limit M)|].
    replace (tableCell G 8) with (address (tableAddress G+8)) by (unfold tableCell,address; rewrite Nat2Z.inj_add; reflexivity).
    apply stack_safe_word with (G:=G); [exact L|exact St|].
    intros i I; unfold InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia.
  - intros p P; rewrite (@frame_load A d u _ 8 F); [exact (mem_base M P)|].
    rewrite base_cell; apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply base_cell_table; assumption].
  - intros p P; rewrite (@frame_load A d u _ 8 F); [exact (mem_length M P)|].
    rewrite length_cell; apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply length_cell_table; assumption].
  - intros p P B; rewrite (@frame_load A d u _ 8 F); [exact (mem_halves M P B)|].
    rewrite halves_cell; apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply halves_cell_table; assumption].
  - intros i value At; rewrite (frame_memory F); [exact (mem_rom M i At)|].
    apply stack_safe_table with (G:=G); [exact L|exact St|apply rom_byte_table; apply nth_error_Some; rewrite At; discriminate].
  - intros x S; apply K,(mem_stack M),S.
  - intros x S; apply K,(mem_result M),S.
  - intros g B; rewrite (@frame_load A d u _ 8 F); [exact (mem_global M B)|].
    apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply global_in_table,global_cell; assumption].
Qed.
Print Assumptions physical_memory_frame.
End AguaLPhysicalMemoryFrame.
