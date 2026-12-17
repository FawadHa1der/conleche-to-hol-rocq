(** Recover both physical reads from the current parent frame. The
    arena descriptor holds the number of words, as required by Len64T. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PresizeReads X64NanonFindHead
  X64RomParentFrame X64RomArenaSource AguaL AguaLTable AguaLTableFacts AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLCompilerLeaf
  AguaLCheckLoadedNanonPush AguaCheckerTable.
Import X64Words X64 X64Memory X64PresizeReads X64NanonFindHead
  X64RomParentFrame X64RomArenaSource AguaLTable AguaLTableFacts AguaLHeapView
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLCompilerLeaf
  AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomArenaReads.

Lemma arena_slot :
  dom64 checkerTable (AguaL.tier0 0) = true /\
  AguaLTable.len64 checkerTable (AguaL.tier0 0) = 1496.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque checkerTable nanonPushed load.
Lemma cursor_address G d :
  LayoutOk G -> layoutTable G = checkerTable ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  addr d (slot R15 43072) = offset (headerBase G 1) 0.
Proof.
  intros Layout Table Base. destruct control_slot as [Dom Off].
  rewrite <- Table in Dom, Off.
  change (W (U (regs d R15) + 43072 + 0) = offset (headerBase G 1) 0).
  rewrite Base. unfold headerBase.
  rewrite address_offset, (@layout_relative G Layout _ _ Dom Off).
  unfold address. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. now f_equal.
Qed.

Lemma cursor_read {b G input pins origin d} :
  LayoutOk G -> layoutTable G = checkerTable -> ParentFrame b G input pins origin d ->
  load 8 (dmem d) (addr d (slot R15 43072)) = Some (U (W 0)).
Proof.
  intros Layout Table [M _ _ Base _ _ _ _ _ _ _].
  pose proof (proj1 control_slot) as Dom. rewrite <- Table in Dom.
  rewrite (cursor_address G d Layout Table Base).
  exact (probe_read G (nanonPushed input pins) d 1 0 M Dom
    (probe_checked _ 1 0 ltac:(unfold wordModulus; lia) (cursor_zero input pins))).
Qed.

Lemma length_read {b G input pins origin d} :
  layoutTable G = checkerTable -> ParentFrame b G input pins origin d ->
  regs d RAX = W 0 ->
  load 8 (dmem d) (addr d (Addr R15 (Some (RAX,Sc8)) 1496)) = Some (U (W 4294967296)).
Proof.
  intros Table [M _ _ Base _ _ _ _ _ _ _] Zero.
  destruct arena_slot as [Dom Len]. rewrite <- Table in Dom, Len.
  assert (At : addr d (Addr R15 (Some (RAX,Sc8)) 1496) = tableCell G 1496).
  { change (W (U (regs d R15) + 1496 + 8 * U (regs d RAX)) =
            W (Z.of_nat (tableAddress G) + 1496)).
    rewrite Base, Zero. change (U (W 0)) with 0. rewrite Z.mul_0_r, Z.add_0_r. reflexivity. }
  rewrite At, <- Len, <- (arena_words input pins), (mem_size64 M _ Dom).
  exact (mem_length M (proj2 (@table_pos64_bounds _ _ Dom))).
Qed.

End X64RomArenaReads.
