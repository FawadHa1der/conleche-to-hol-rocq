(** The entire bounded copy destination, including the zero-count case,
    lies in its declared physical word array. No endpoint or wrap premise
    is added beyond LayoutOk and the source command's range test. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLHeapView AguaLWordArrays AguaLCopyRegions
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalArrayRegions AguaLPhysicalStoreRegions.
Import X64Words X64 X64Frames AguaLHeapView AguaLWordArrays AguaLCopyRegions
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalArrayRegions AguaLPhysicalStoreRegions.
Set Implicit Arguments.
Module AguaLPhysicalCopyRegions.
Theorem physical_copy_addresses G m d a j n : LayoutOk G -> MemRel G m (dmem d) -> dom64 (layoutTable G) a=true ->
  (U j+U n<=Z.of_nat (List.length (AguaL.words m a)))%Z ->
  ArrayAddresses G (pos64 (layoutTable G) a)
    (region (wordPointer (wordBase (layoutWorld G) a) j) (8*Z.to_nat (U n))).
Proof.
  intros L M Dom Bound; rewrite (mem_size64 M a Dom) in Bound.
  pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo P].
  pose proof (@layout_word_end G (pos64 (layoutTable G) a) L Lo P) as End.
  rewrite wordPointer_offset,declared_word_base by exact Dom.
  rewrite address_offset; apply array_slice_addresses; [exact L|exact P|].
  rewrite word_width by exact Lo; apply Nat2Z.inj_le; rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z2Nat.id by (pose proof (U_range j); pose proof (U_range n); lia).
  cbn [Z.of_nat]; lia.
Qed.
Print Assumptions physical_copy_addresses.
End AguaLPhysicalCopyRegions.
