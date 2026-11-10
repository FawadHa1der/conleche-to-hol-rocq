(** Initialization touches only its consecutive table bytes.  Mapped zeros
    elsewhere in the caller's region and disjoint input buffers survive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalGlobalRegions AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiRomMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalGlobalRegions AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiRomMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiMemoryFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Definition ZeroRegion m base size := forall x,base<=x<base+size -> m (address x)=Some (B 0).
Lemma abi_values_within_region t base size input n pins np : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  8*List.length (abiVals t)<size.
Proof.
  intros Check Geometry; pose proof (@abi_values_table_bound t Check).
  destruct (@abi_table_checked t Check) as [_ [Table _]]; pose proof abi_table_half_slot.
  pose proof (@abi_slots_at_least_two t Check); pose proof abi_slot_positive.
  destruct Geometry; unfold abiNeed in *; nia.
Qed.
Theorem initialized_outside t registers base m x : registers R8=address base ->
  (Z.of_nat (base+8*List.length (abiVals t))<wordModulus)%Z -> (Z.of_nat x<wordModulus)%Z ->
  (x<base \/ base+8*List.length (abiVals t)<=x) ->
  initializedMemory registers t m (address x)=m (address x).
Proof.
  intros Base End X Away; unfold initializedMemory; apply setup_memory_outside; intros j J.
  rewrite (@setup_cell_natural registers base 0 Base),address_offset.
  intro Same; apply address_injective in Same; lia.
Qed.
Theorem initialized_owned registers t m x : Owned m x -> Owned (initializedMemory registers t m) x.
Proof. apply setup_stores_owned. Qed.
Theorem initialized_region_owned t registers base size m x : ZeroRegion m base size -> base<=x<base+size ->
  Owned (initializedMemory registers t m) (address x).
Proof. intros Zero X; apply initialized_owned; exists (B 0); apply Zero,X. Qed.
Theorem initialized_zero_after t registers base size input n pins np m x : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> registers R8=address base -> ZeroRegion m base size ->
  base+8*List.length (abiVals t)<=x -> x<base+size -> initializedMemory registers t m (address x)=Some (B 0).
Proof.
  intros Check Geometry Base Zero Lower Upper; pose proof (@abi_values_within_region t base size input n pins np Check Geometry) as Size.
  pose proof (abi_geom_region _ _ _ _ _ _ _ Geometry) as End.
  rewrite (@initialized_outside t registers base m x Base) by (try lia; auto); apply Zero; lia.
Qed.
Theorem setup_owned_from_zero t d base size input n pins np : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> regs d R8=address base -> ZeroRegion (dmem d) base size -> SetupOwned 0 (abiVals t) d.
Proof.
  intros Check Geometry Base Zero i Index; pose proof (@abi_values_within_region t base size input n pins np Check Geometry) as Size.
  apply load_owned; intros j J.
  change (Owned (dmem d) (offset (setupCell (regs d) (0+8*i)) j)).
  rewrite (@setup_cell_natural (regs d) base (0+8*i) Base),address_offset.
  exists (B 0); apply Zero; lia.
Qed.
Print Assumptions initialized_zero_after.
Print Assumptions setup_owned_from_zero.
End AguaLAbiMemoryFrame.
