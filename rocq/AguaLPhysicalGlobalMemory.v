(** An actual framed global-cell update reconstructs the complete physical
    MemRel for source setGlobal. All nonselected observations are derived
    from physical separation, and ownership follows the real machine trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64Ownership AguaL AguaLTable AguaLTableFacts
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions.
Import X64Words X64 X64Memory X64Frames X64Ownership AguaLTable AguaLTableFacts
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions.
Set Implicit Arguments.
Module AguaLPhysicalGlobalMemory.
Theorem physical_global_memory G m d u g value : LayoutOk G -> MemRel G m (dmem d) -> (g<ng (layoutTable G))%nat ->
  Frame (region (address (globalAddress G g)) 8) d u -> Keeps d u ->
  load 8 (dmem u) (address (globalAddress G g))=Some (U value) ->
  MemRel G (AguaL.setGlobal m g value) (dmem u).
Proof.
  intros L M Gg F Keep Read; constructor.
  - exact (mem_size8 M).
  - exact (mem_size64 M).
  - intros a Dom i b At; change (nth_error (AguaL.bytes m a) i=Some b) in At; rewrite (frame_memory F); [exact (mem_get8 M a Dom i At)|].
    assert (I : (i<arraySize G (pos8 (layoutTable G) a))%nat).
    { rewrite <-(mem_size8 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    apply global_region_away; [exact L|exact Gg|apply byte_cell_bound; assumption|].
    apply array_not_global_cell; [exact L|exact Gg|apply byte_cell_array; assumption].
  - intros a Dom i b At; change (nth_error (AguaL.words m a) i=Some b) in At; rewrite (@frame_load _ d u _ 8 F); [exact (mem_get64 M a Dom i At)|].
    assert (I : (i<arraySize G (pos64 (layoutTable G) a))%nat).
    { rewrite <-(mem_size64 M a Dom); apply nth_error_Some; rewrite At; discriminate. }
    pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
    intros j J; rewrite address_offset; apply global_region_away;
      [exact L|exact Gg|apply word_cell_bound; assumption|apply array_not_global_cell; [exact L|exact Gg|apply word_cell_array; assumption]].
  - rewrite (@frame_load _ d u _ 8 F); [exact (mem_limit M)|].
    replace (tableCell G 8) with (address (tableAddress G+8)) by (unfold tableCell,address; rewrite Nat2Z.inj_add; reflexivity).
    intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
    + apply table_address_bound with (G:=G); [exact L|unfold InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia].
    + apply descriptor_not_global_cell; unfold descriptorEnd; lia.
  - intros p P; rewrite (@frame_load _ d u _ 8 F); [exact (mem_base M P)|].
    rewrite base_cell; intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
    + apply table_address_bound with (G:=G); [exact L|apply base_cell_table; assumption].
    + apply descriptor_not_global_cell,base_cell_descriptor; assumption.
  - intros p P; rewrite (@frame_load _ d u _ 8 F); [exact (mem_length M P)|].
    rewrite length_cell; intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
    + apply table_address_bound with (G:=G); [exact L|apply length_cell_table; assumption].
    + apply descriptor_not_global_cell,length_cell_descriptor; assumption.
  - intros p P B; rewrite (@frame_load _ d u _ 8 F); [exact (mem_halves M P B)|].
    rewrite halves_cell; intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
    + apply table_address_bound with (G:=G); [exact L|apply halves_cell_table; assumption].
    + apply descriptor_not_global_cell,halves_cell_descriptor; assumption.
  - intros i b At; rewrite (frame_memory F); [exact (mem_rom M i At)|].
    assert (I : (i<List.length (rom (layoutTable G)))%nat) by (apply nth_error_Some; rewrite At; discriminate).
    apply global_region_away; [exact L|exact Gg| |].
    + apply table_address_bound with (G:=G); [exact L|apply rom_byte_table,I].
    + apply descriptor_not_global_cell,rom_byte_descriptor,I.
  - intros x X; apply Keep,(mem_stack M),X.
  - intros x X; apply Keep,(mem_result M),X.
  - intros h H; cbn [AguaL.setGlobal AguaL.globals]; destruct (Nat.eq_dec h g) as [Eq|Other].
    + subst h; rewrite Nat.eqb_refl; exact Read.
    + rewrite (proj2 (Nat.eqb_neq h g) Other); rewrite (@frame_load _ d u _ 8 F); [exact (mem_global M H)|].
      intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
      * apply table_address_bound with (G:=G); [exact L|apply global_in_table,global_cell; assumption].
      * apply other_global_not_cell; assumption.
Qed.
Print Assumptions physical_global_memory.
End AguaLPhysicalGlobalMemory.
