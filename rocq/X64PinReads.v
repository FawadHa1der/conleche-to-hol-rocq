(** Reads made by the inlined pin loop in check_a. The input byte comes
    from the loaded pins array and the comparison byte from the concrete
    checker table's ROM. The intermediate register states retain d's
    memory up to the increment of the loop index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CheckAPinStart
  X64PinLoopFrame AguaL AguaLTable AguaLTableFacts AguaLCompilerLeaf
  AguaLHeapView AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLAbiInitialHeap AguaLCheckLoadedCapacity AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64Memory X64CheckAPinStart X64PinLoopFrame
  AguaLTable AguaLTableFacts AguaLCompilerLeaf AguaLHeapView AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalTableState AguaLAbiInitialHeap AguaLCheckLoadedCapacity.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PinReads.

Definition pinBase G := address (arrayAddress G (pos8 (layoutTable G) pinsArray)).

Lemma pin_rom_slice : skipn 17099 (rom checkerTable) = AguaCheckerInlinedData0001.
Proof. reflexivity. Qed.

Lemma pin_rom_disp : romBase checkerTable + Z.of_nat 17099 = 21507.
Proof. vm_compute; reflexivity. Qed.

Local Opaque checkerTable AguaCheckerInlinedData0001 loaded.

Lemma loop_length G input pins d i e :
  layoutTable G = checkerTable -> LoopFrame G (loaded input pins) d i ->
  dmem e = dmem d -> regs e R15 = regs d R15 ->
  load 8 (dmem e) (addr e (slot R15 1488)) = Some (U (address (List.length pins))).
Proof.
  intros Table Frame Mem Reg. pose proof (loop_memory _ _ _ _ Frame) as M.
  assert (T : U (regs e R15) = Z.of_nat (tableAddress G))
    by (rewrite Reg; exact (loop_table _ _ _ _ Frame)).
  destruct pins_location as [Dom [Len _]]. rewrite <- Table in Dom, Len.
  change (load 8 (dmem e) (descriptor e 1488) = Some (U (address (List.length pins)))).
  rewrite Mem, (@descriptor_table_cell G e 1488 T), <- Len.
  pose proof (mem_size8 M pinsArray Dom) as Size. rewrite loaded_pins in Size.
  rewrite Size. apply (mem_length M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Lemma loop_base G input pins d i e :
  layoutTable G = checkerTable -> LoopFrame G (loaded input pins) d i ->
  dmem e = dmem d -> regs e R15 = regs d R15 ->
  load 8 (dmem e) (addr e (slot R15 24)) = Some (U (pinBase G)).
Proof.
  intros Table Frame Mem Reg. pose proof (loop_memory _ _ _ _ Frame) as M.
  assert (T : U (regs e R15) = Z.of_nat (tableAddress G))
    by (rewrite Reg; exact (loop_table _ _ _ _ Frame)).
  destruct pins_location as [Dom [_ Base]]. rewrite <- Table in Dom, Base.
  change (load 8 (dmem e) (descriptor e 24) = Some (U (pinBase G))).
  rewrite Mem, (@descriptor_table_cell G e 24 T), <- Base.
  unfold pinBase, base8. apply (mem_base M).
  pose proof (@table_pos8_bounds _ _ Dom). lia.
Qed.

Lemma load_single (m : memory) a x : m a = Some x -> load 1 m a = Some (UB x).
Proof. intro Read. cbn [load]. rewrite Read. now rewrite Z.add_0_r. Qed.

Lemma loop_pin G input pins d i e x :
  layoutTable G = checkerTable -> LoopFrame G (loaded input pins) d i ->
  dmem e = dmem d -> regs e RCX = pinBase G -> U (regs e RAX) = Z.of_nat i ->
  nth_error pins i = Some x ->
  load 1 (dmem e) (addr e (Addr RCX (Some (RAX,Sc1)) 0)) = Some (UB x).
Proof.
  intros Table Frame Mem Base Index Byte.
  pose proof (loop_memory _ _ _ _ Frame) as M.
  destruct pins_location as [Dom _]. rewrite <- Table in Dom.
  assert (At : addr e (Addr RCX (Some (RAX,Sc1)) 0) = offset (pinBase G) i).
  { change (W (U (regs e RCX) + 0 + 1 * U (regs e RAX)) = offset (pinBase G) i).
    rewrite Base, Index, Z.add_0_r, Z.mul_1_l. reflexivity. }
  rewrite Mem, At. unfold pinBase. rewrite address_offset. apply load_single.
  apply (mem_get8 M pinsArray Dom i). now rewrite loaded_pins.
Qed.

Lemma loop_rom G input pins d i e x :
  layoutTable G = checkerTable -> LoopFrame G (loaded input pins) d i ->
  dmem e = dmem d -> regs e R15 = regs d R15 -> U (regs e RCX) = Z.of_nat i ->
  nth_error AguaCheckerInlinedData0001 i = Some x ->
  load 1 (dmem e) (addr e (Addr R15 (Some (RCX,Sc1)) 21507)) = Some (UB x).
Proof.
  intros Table Frame Mem Reg Index Byte.
  pose proof (loop_memory _ _ _ _ Frame) as M.
  rewrite <- pin_rom_slice, nth_error_skipn, <- Table in Byte.
  assert (At : addr e (Addr R15 (Some (RCX,Sc1)) 21507) =
               address (romStart G + (17099 + i))).
  { rewrite <- address_offset, <- rom_cell.
    change (W (U (regs e R15) + 21507 + 1 * U (regs e RCX)) =
            W (U (W (Z.of_nat (tableAddress G) + romBase (layoutTable G))) +
               Z.of_nat (17099 + i))).
    rewrite U_W, W_add_mod, Reg, (loop_table _ _ _ _ Frame), Index, Table,
      Z.mul_1_l, Nat2Z.inj_add, <- pin_rom_disp.
    f_equal. now rewrite !Z.add_assoc. }
  rewrite Mem, At. apply load_single. exact (mem_rom M _ Byte).
Qed.

Print Assumptions loop_length.
Print Assumptions loop_base.
Print Assumptions loop_pin.
Print Assumptions loop_rom.
End X64PinReads.
