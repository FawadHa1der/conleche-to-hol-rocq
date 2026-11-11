(** Phase-B descriptor/ROM writes leave every old live word cell intact,
    including the relative table array. The checked table places those
    cells strictly after the initializer's actual write interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiArraySlots AguaLAbiRegionMemory AguaLAbiValueBounds
  AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialStores.
Import ListNotations X64Words X64 X64MemoryFrames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiArraySlots AguaLAbiRegionMemory AguaLAbiValueBounds
  AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialStores.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialWordFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_initializer_word_load t registers base size input n pins np out hdrf ctlf hw m p i :
  abiTabOk t=true -> abiNeed t<=size -> (Z.of_nat (base+size)<wordModulus)%Z -> registers R8=address base ->
  2<=p -> p<nb t+nw t -> i<arraySize (abiLayout t base input n pins np) p ->
  load 8 (seqInitializedMemory registers t out hdrf ctlf hw m)
    (address (arrayAddress (abiLayout t base input n pins np) p+8*i))=
  load 8 m (address (arrayAddress (abiLayout t base input n pins np) p+8*i)).
Proof.
  intros Check Need Fit Base Low High I.
  assert (Positive:(0<wordModulus)%Z) by (unfold wordModulus; lia).
  assert (Geometry:AbiGeom t base size 0 0 0 0) by (constructor; try lia; intros x H; lia).
  apply load_ext; intros j J; rewrite address_offset.
  assert (Cell:InWordArray (abiLayout t base input n pins np) p
    (arrayAddress (abiLayout t base input n pins np) p+8*i+j)) by (unfold InWordArray; lia).
  pose proof (@abi_word_region t base input n pins np p _ Check Low High Cell) as Region.
  pose proof (@abi_values_table_bound t Check) as Values.
  pose proof (@abi_table_region_bound t base size 0 0 0 0 Check Geometry) as Table.
  eapply seq_initialized_outside; [exact Base|rewrite seq_values_length; lia|lia|].
  rewrite seq_values_length; right; lia.
Qed.
Print Assumptions seq_initializer_word_load.
End AguaLAbiSequentialWordFrame.
