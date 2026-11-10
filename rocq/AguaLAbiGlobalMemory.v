(** The pre-setup mode store survives initialization and denotes source
    setGlobal. The incoming zero-memory fact is about the real caller state,
    not the already modified mode state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames X64Ownership AguaL AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalMemory AguaLAbiLayout AguaLAbiLayoutOk
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialMemory
  AguaLAbiStorePoint AguaLAbiGlobalPreserve.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames X64Ownership AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalMemory AguaLAbiLayout AguaLAbiLayoutOk
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialMemory
  AguaLAbiStorePoint AguaLAbiGlobalPreserve.
Unset Implicit Arguments.
Module AguaLAbiGlobalMemory.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem abi_global_memory t original base size inputPointer pinPointer input pins g value :
  abiTabOk t=true -> abiIO t=true -> (g<ng t)%nat ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  MemRel (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (AguaL.setGlobal (initialHeap t input pins) g value)
    (initializedMemory (regs original) t
      (store 8 (dmem original) (address (globalAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) g)) (U value))).
Proof.
  intros Check IO Gg Geometry Registers Zero Input Pins.
  pose proof (@abi_initial_memory t (regs original) base size inputPointer pinPointer input pins (dmem original)
    Check IO Geometry Registers Zero Input Pins) as Memory.
  eapply physical_global_memory with
    (d:=setMem original (initializedMemory (regs original) t (dmem original)))
    (u:=setMem original (initializedMemory (regs original) t
      (store 8 (dmem original) (address (globalAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) g)) (U value)))).
  - eapply abi_layout_correct; eassumption.
  - exact Memory.
  - exact Gg.
  - apply initialized_store_frame.
  - unfold Keeps; cbn [setMem dmem]; unfold initializedMemory.
    apply setup_lifts_ownership,store_ownership.
  - cbn [setMem dmem]; rewrite initialized_global_same with (base:=base) (size:=size) (input:=inputPointer)
      (n:=List.length input) (pins:=pinPointer) (np:=List.length pins);
      [apply load_store_word|exact Check|exact Geometry|exact (setup_register_base _ _ _ _ _ _ Registers)|exact Gg].
Qed.
Print Assumptions abi_global_memory.
End AguaLAbiGlobalMemory.
