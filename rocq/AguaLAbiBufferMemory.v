(** The initialized table preserves each byte of the caller's two disjoint
    input buffers, using the ABI geometry and exact store frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLPhysicalLayout AguaLAbiLayout
  AguaLAbiStores AguaLAbiDescriptorMemory AguaLAbiMemoryFrame.
Import X64Words X64 AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorMemory AguaLAbiMemoryFrame.
Set Implicit Arguments.
Module AguaLAbiBufferMemory.
Theorem initialized_input_byte t registers base size input n pins np m i : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> registers R8=address base -> (i<n)%nat ->
  initializedMemory registers t m (address (input+i))=m (address (input+i)).
Proof.
  intros Check Geometry Base Index.
  pose proof (@abi_values_within_region t base size input n pins np Check Geometry) as Size.
  destruct Geometry as [Need Region Input Pins SeparateInput SeparatePins SeparateBuffers].
  apply (@initialized_outside t registers base m (input+i) Base); try lia.
  specialize (SeparateInput (input+i)%nat ltac:(lia)); lia.
Qed.
Theorem initialized_pin_byte t registers base size input n pins np m i : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> registers R8=address base -> (i<np)%nat ->
  initializedMemory registers t m (address (pins+i))=m (address (pins+i)).
Proof.
  intros Check Geometry Base Index.
  pose proof (@abi_values_within_region t base size input n pins np Check Geometry) as Size.
  destruct Geometry as [Need Region Input Pins SeparateInput SeparatePins SeparateBuffers].
  apply (@initialized_outside t registers base m (pins+i) Base); try lia.
  specialize (SeparatePins (pins+i)%nat ltac:(lia)); lia.
Qed.
Print Assumptions initialized_pin_byte.
End AguaLAbiBufferMemory.
