(** Consecutive setup stores preserve the caller's mapped stack and return
    address, and provide mapped table-save bytes from the actual zero region. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryFrames X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame
  AguaLAbiCall AguaLAbiCallerLayout.
Import ListNotations X64Words X64 X64MemoryFrames X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiMemoryFrame
  AguaLAbiCall AguaLAbiCallerLayout.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiCallerMemory.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem abi_initialized_caller_byte t base size inputPointer pinPointer sp input pins target d x :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> abiNeed t<=size ->
  sp-24<=x<sp+8 -> initializedMemory (regs d) t (dmem d) (address x)=dmem d (address x).
Proof.
  intros Check Call Need X; pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  pose proof (@abi_values_within_region t base size inputPointer (List.length input) pinPointer (List.length pins) Check Geometry) as Values.
  pose proof (call_region_fit Call); pose proof (call_stack_fit Call).
  destruct (call_caller Call X) as [_ [Away _]].
  apply initialized_outside with (base:=base); [exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|lia|lia|lia].
Qed.
Theorem abi_initialized_return t base size inputPointer pinPointer sp input pins target d :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> abiNeed t<=size ->
  load 8 (initializedMemory (regs d) t (dmem d)) (address sp)=Some (U target).
Proof.
  intros Check Call Need; rewrite <-(call_return Call); apply load_ext; intros j J.
  rewrite address_offset; eapply abi_initialized_caller_byte; [exact Check|exact Call|exact Need|].
  pose proof (call_stack_room Call); lia.
Qed.
Theorem abi_initialized_caller_owned t base size inputPointer pinPointer sp input pins target d x :
  AbiCall base size inputPointer pinPointer sp input pins target d -> sp-24<=x<sp+8 ->
  Owned (initializedMemory (regs d) t (dmem d)) (address x).
Proof. intros Call X; apply initialized_owned; exact (proj1 (call_caller Call X)). Qed.
Theorem abi_initialized_save_owned t base size inputPointer pinPointer sp input pins target d x :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> abiNeed t<=size ->
  tableEnd (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))<=x<
    tableEnd (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))+32 ->
  Owned (initializedMemory (regs d) t (dmem d)) (address x).
Proof.
  intros Check Call Need X; eapply initialized_region_owned; [exact (call_zero Call)|].
  eapply abi_save_inside; [exact Check|eapply abi_call_geometry; eassumption|exact X].
Qed.
Print Assumptions abi_initialized_return.
End AguaLAbiCallerMemory.
