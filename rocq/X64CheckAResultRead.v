(** The relative control array begins at byte 43072. The descriptor
    and checker minimum guarantee word 130 even after par_compact. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PresizeReads
  X64NanonFindHead X64CheckAPresize AguaL AguaLTable AguaLHeapView AguaLCompilerLeaf
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaCheckerTable.
Import X64Words X64 X64Memory X64PresizeReads X64NanonFindHead X64CheckAPresize
  AguaLTable AguaLHeapView AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAResultRead.
Local Opaque checkerTable load.

Theorem result_read G m d :
  LayoutOk G -> layoutTable G = checkerTable -> MemRel G m (dmem d) ->
  U (regs d R15) = Z.of_nat (tableAddress G) ->
  exists x, AguaL.ld64 m (AguaL.tier0 1) (W 130) = AguaL.Ok x /\
    load 8 (dmem d) (addr d (slot R15 44112)) = Some (U x).
Proof.
  intros Layout Table M Base. destruct control_slot as [Dom Off].
  pose proof (proj2 checker_sizes) as Minimum.
  rewrite <- Table in Dom, Off, Minimum.
  assert (At : addr d (slot R15 44112) = offset (headerBase G 1) (8*130)).
  { change (descriptor d 44112 = offset (headerBase G 1) (8*130)).
    rewrite (@descriptor_table_cell G d 44112 Base).
    unfold headerBase. rewrite address_offset, (@layout_relative G Layout _ _ Dom Off).
    unfold tableCell, address. rewrite !Nat2Z.inj_add, Z2Nat.id by lia.
    f_equal. lia. }
  assert (InRange : nth_error (AguaL.words m (AguaL.tier0 1)) 130 <> None).
  { apply nth_error_Some.
    exact (@mem_minimum G m (dmem d) _ 130 Layout M Dom ltac:(rewrite Minimum; lia)). }
  destruct (nth_error (AguaL.words m (AguaL.tier0 1)) 130) as [x|] eqn:Read;
    [|contradiction].
  exists x. split.
  - unfold AguaL.ld64. change (W 130) with (address 130).
    rewrite address_value, AguaL.getZ_nat by (unfold wordModulus; lia).
    rewrite Read. reflexivity.
  - rewrite At. unfold headerBase. rewrite address_offset.
    exact (mem_get64 M (AguaL.tier0 1) Dom 130 Read).
Qed.
End X64CheckAResultRead.
