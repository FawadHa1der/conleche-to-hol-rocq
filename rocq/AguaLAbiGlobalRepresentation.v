(** A concrete global store preserves the initial stack-top descriptor as
    well as every observation in MemRel. This is used by the in-place ABI,
    whose three stores may select the same global and therefore stay ordered. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaL AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions
  AguaLPhysicalGlobalRegions AguaLPhysicalGlobalMemory AguaLAbiDescriptorMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions
  AguaLPhysicalGlobalMemory AguaLAbiDescriptorMemory.
Set Implicit Arguments.
Module AguaLAbiGlobalRepresentation.
Definition abiWritten G g value d :=
  setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value)).
Theorem abi_written_memory G m g value d : LayoutOk G -> MemRel G m (dmem d) ->
  (g<ng (layoutTable G))%nat -> MemRel G (AguaL.setGlobal m g value) (dmem (abiWritten G g value d)).
Proof.
  intros L M Gg; eapply physical_global_memory with (d:=d).
  - exact L.
  - exact M.
  - exact Gg.
  - apply frame_store.
  - apply store_ownership.
  - apply load_store_word.
Qed.
Theorem abi_written_descriptors G m g value d : LayoutOk G -> MemRel G m (dmem d) ->
  AbiDescriptors G (dmem d) -> (g<ng (layoutTable G))%nat ->
  AbiDescriptors G (dmem (abiWritten G g value d)).
Proof.
  intros L M Descriptors Gg.
  pose proof (@abi_written_memory G m g value d L M Gg) as Updated.
  constructor.
  - rewrite (@frame_load _ d (abiWritten G g value d) _ 8 (frame_store _ _ _ _)).
    + exact (abi_descriptor_top _ _ Descriptors).
    + replace (tableCell G 0) with (address (tableAddress G)) by
        (unfold tableCell,address; rewrite Z.add_0_r; reflexivity).
      intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |].
      * apply table_address_bound with (G:=G); [exact L|].
        unfold InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia.
      * apply descriptor_not_global_cell; unfold descriptorEnd; lia.
  - exact (mem_limit Updated).
  - exact (mem_base Updated).
  - exact (mem_length Updated).
  - intros p P; apply (mem_halves Updated); lia.
Qed.
Print Assumptions abi_written_descriptors.
End AguaLAbiGlobalRepresentation.
