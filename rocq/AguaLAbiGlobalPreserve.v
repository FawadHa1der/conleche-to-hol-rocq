(** Setup's descriptor/ROM writes preserve existing globals. This matters
    because ca_start_a and ca_start_a0 store mode before entering ca_setup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiRegionMemory.
Import ListNotations X64Words X64 X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiRegionMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiGlobalPreserve.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem initialized_global_same t registers base size input n pins np m g :
  abiTabOk t=true -> AbiGeom t base size input n pins np -> registers R8=address base -> g<ng t ->
  load 8 (initializedMemory registers t m) (address (globalAddress (abiLayout t base input n pins np) g))=
    load 8 m (address (globalAddress (abiLayout t base input n pins np) g)).
Proof.
  intros Check Geometry Base Gg; apply load_ext; intros j J; rewrite address_offset.
  assert (Cell:InGlobal (abiLayout t base input n pins np) (globalAddress (abiLayout t base input n pins np) g+j))
    by (apply global_cell; assumption).
  pose proof (@abi_table_region t base size input n pins np _ Check Geometry (global_in_table Cell)) as Region.
  pose proof (@abi_values_within_region t base size input n pins np Check Geometry) as Values.
  pose proof (abi_geom_region _ _ _ _ _ _ _ Geometry) as End.
  apply initialized_outside with (base:=base); [exact Base|lia|lia|right].
  rewrite <-(@initialized_descriptor_end t base input n pins np).
  unfold InGlobal,globalStart,resultStart in Cell; lia.
Qed.
Print Assumptions initialized_global_same.
End AguaLAbiGlobalPreserve.
