(** Actual MOV/ADD/store execution establishes the source heap's physical
    representation. The proof composes instruction semantics and proved
    geometry; its premises describe only incoming buffers and a zero region. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialMemory.
Import ListNotations X64Words X64 X64Hoare AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiInitialMemory.
Set Implicit Arguments.
Module AguaLAbiInitialize.
Record Initialized t base inputPointer pinPointer input pins original ready : Prop := {
  initialized_registers : forall r,r<>RAX -> regs ready r=regs original r;
  initialized_zmms : zmms ready=zmms original;
  initialized_layout : LayoutOk (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins));
  initialized_memory : MemRel (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (initialHeap t input pins) (dmem ready);
  initialized_descriptors : AbiDescriptors (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (dmem ready);
  initialized_bytes : dmem ready=initializedMemory (regs original) t (dmem original)
}.
Theorem abi_initialize_correct t original base size inputPointer pinPointer input pins :
  abiTabOk t=true -> abiIO t=true ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters (regs original) base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion (dmem original) base size ->
  (forall i b,nth_error input i=Some b -> dmem original (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> dmem original (address (pinPointer+i))=Some b) ->
  Triple (storesCode 0 (abiVals t)) (fun d=>d=original)
    (Initialized t base inputPointer pinPointer input pins original).
Proof.
  intros Check IO Geometry Registers Zero Input Pins.
  pose proof (@setup_register_base (regs original) base inputPointer (List.length input) pinPointer (List.length pins) Registers) as Base.
  eapply triple_weaken; [intros d Eq; exact Eq| |apply abi_stores_correct; eapply setup_owned_from_zero; eauto].
  intros ready Result; constructor.
  - exact (setup_stores_regs Result).
  - exact (setup_stores_zmms Result).
  - eapply abi_layout_correct; eauto.
  - rewrite (setup_stores_memory Result); eapply abi_initial_memory; eauto.
  - rewrite (setup_stores_memory Result); eapply AguaLAbiDescriptorMemory.initialized_descriptors; eauto.
  - exact (setup_stores_memory Result).
Qed.
Print Assumptions abi_initialize_correct.
End AguaLAbiInitialize.
