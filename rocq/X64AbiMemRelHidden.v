(** Re-enter the compiler simulation at an internal CALL. The logical
    machine hides the instruction image. Hiding preserves the represented
    heap and the return word because the ABI regions contain every byte
    read by these two preconditions. No initial heap shape is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLAbiLayout AguaLAbiSeparation AguaLAbiRegionMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalFrame AguaLAbiLayout AguaLAbiSeparation AguaLAbiRegionMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64AbiMemRelHidden.

Definition LayoutCell G x := InTable G x \/ InStack G x \/ InArrays G x.
Definition LayoutApart (image : memory) G :=
  forall x, LayoutCell G x -> image (address x) = None.

Lemma abi_layout_cell t base size ip ni pp np sp x :
  abiTabOk t = true -> AbiGeom t base size ip ni pp np ->
  LayoutCell (abiLayout t base ip ni pp np) x ->
  AbiAddress base size ip ni pp np sp x.
Proof.
  intros Check Geom [Table|[Stack|[p [Bound Array]]]].
  - left. left. exact (@abi_table_region t base size ip ni pp np x Check Geom Table).
  - left. left. exact (@abi_stack_region t base size ip ni pp np x Check Geom Stack).
  - destruct (@abi_array_locations t base ip ni pp np p x Check Bound Array)
      as [[_ Input]|[[_ Pins]|[Low Word]]].
    + right. left. exact Input.
    + right. right. exact Pins.
    + left. left. exact (@abi_word_inside_region t base size ip ni pp np p x
        Check Geom Low Bound Word).
Qed.

Theorem abi_layout_apart image t base size ip ni pp np sp :
  abiTabOk t = true -> AbiGeom t base size ip ni pp np ->
  AbiImageApart image base size ip ni pp np sp ->
  LayoutApart image (abiLayout t base ip ni pp np).
Proof.
  intros Check Geom Apart x Cell.
  exact (Apart x (abi_layout_cell t base size ip ni pp np sp x Check Geom Cell)).
Qed.

(** Agreement is only needed on the physical layout. The other bytes may
    differ in both value and ownership. In particular, the logical machine
    need not own any code bytes. *)
Lemma memrel_agrees G m (physical logical : memory) :
  (forall x, LayoutCell G x -> logical (address x) = physical (address x)) ->
  MemRel G m physical -> MemRel G m logical.
Proof.
  intros Same M.
  assert (Table : forall x, (forall i, i < 8 -> InTable G (x+i)) ->
      load 8 logical (address x) = load 8 physical (address x)).
  { intros x Range. apply load_ext. intros i I. rewrite address_offset.
    apply Same. left. exact (Range i I). }
  constructor.
  - exact (mem_size8 M).
  - exact (mem_size64 M).
  - intros a Dom i v At. rewrite Same; [exact (mem_get8 M a Dom i At)|].
    right. right. apply byte_cell_array.
    + exact (@table_pos8_bounds (layoutTable G) a Dom).
    + rewrite <- (mem_size8 M a Dom). apply nth_error_Some. rewrite At. discriminate.
  - intros a Dom i v At. rewrite <- (mem_get64 M a Dom i At).
    apply load_ext. intros j J. rewrite address_offset. apply Same. right. right.
    destruct (@table_pos64_bounds (layoutTable G) a Dom) as [Low High].
    apply word_cell_array; [exact Low|exact High| |exact J].
    rewrite <- (mem_size64 M a Dom). apply nth_error_Some. rewrite At. discriminate.
  - rewrite <- (mem_limit M).
    replace (tableCell G 8) with (address (tableAddress G + 8))
      by (unfold tableCell, address; rewrite Nat2Z.inj_add; reflexivity).
    apply Table. intros i I.
    unfold InTable, tableEnd, globalStart, resultStart, descriptorEnd. lia.
  - intros p P. rewrite <- (mem_base M P), base_cell.
    apply Table. intros i I. apply base_cell_table; assumption.
  - intros p P. rewrite <- (mem_length M P), length_cell.
    apply Table. intros i I. apply length_cell_table; assumption.
  - intros p Low High. rewrite <- (mem_halves M Low High), halves_cell.
    apply Table. intros i I. apply halves_cell_table; assumption.
  - intros i v At. rewrite Same; [exact (mem_rom M i At)|].
    left. apply rom_byte_table. apply nth_error_Some. rewrite At. discriminate.
  - intros x Stack. unfold Owned. rewrite (Same x (or_intror (or_introl Stack))).
    exact (@mem_stack G m physical M x Stack).
  - intros x Result. unfold Owned. rewrite (Same x (or_introl (result_in_table Result))).
    exact (@mem_result G m physical M x Result).
  - intros g Bound. rewrite <- (mem_global M Bound).
    apply Table. intros i I. apply global_in_table, global_cell; assumption.
Qed.

Lemma hidden_cell image G d x :
  LayoutApart image G -> LayoutCell G x ->
  dmem (hidden image d) (address x) = dmem d (address x).
Proof.
  intros Apart Cell. change (mask image (dmem d) (address x) = dmem d (address x)).
  unfold mask. now rewrite (Apart x Cell).
Qed.

Theorem memrel_hidden image G m d :
  LayoutApart image G -> MemRel G m (dmem d) -> MemRel G m (dmem (hidden image d)).
Proof.
  intros Apart M. apply (memrel_agrees G m (dmem d)); [|exact M].
  intros x Cell. exact (hidden_cell image G d x Apart Cell).
Qed.

Corollary abi_memrel_hidden image t base size ip ni pp np sp m d :
  abiTabOk t = true -> AbiGeom t base size ip ni pp np ->
  AbiImageApart image base size ip ni pp np sp ->
  MemRel (abiLayout t base ip ni pp np) m (dmem d) ->
  MemRel (abiLayout t base ip ni pp np) m (dmem (hidden image d)).
Proof.
  intros Check Geom Apart M. refine (memrel_hidden image _ m d _ M).
  exact (abi_layout_apart image t base size ip ni pp np sp Check Geom Apart).
Qed.

(** The callee has not allocated its frame yet. FrameBounds at zero
    still includes all eight bytes of the return address at RSP. *)
Lemma return_hidden image G d :
  LayoutApart image G -> FrameBounds G d 0 ->
  load 8 (dmem (hidden image d)) (regs d RSP) = load 8 (dmem d) (regs d RSP).
Proof.
  intros Apart Bounds. apply load_ext. intros i I.
  rewrite <- (address_coordinate (regs d RSP)), address_offset.
  apply (hidden_cell image G d _ Apart). right. left.
  unfold FrameBounds, frameTop in Bounds. unfold InStack. lia.
Qed.
End X64AbiMemRelHidden.
Print Assumptions X64AbiMemRelHidden.abi_layout_apart.
Print Assumptions X64AbiMemRelHidden.memrel_hidden.
Print Assumptions X64AbiMemRelHidden.abi_memrel_hidden.
Print Assumptions X64AbiMemRelHidden.return_hidden.
