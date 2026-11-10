(** Construct all trampoline preconditions from the incoming ABI call and
    the proved ca_setup postcondition, including caller/save byte ownership. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineSaved AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiInitialize AguaLAbiTail AguaLAbiSetup
  AguaLAbiCall AguaLAbiCallerLayout AguaLAbiCallerMemory.
Import ListNotations X64Words X64 X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLTrampolineInput AguaLTrampolineSaved AguaLAbiLayout AguaLAbiArrayBounds AguaLAbiRegionMemory
  AguaLAbiDescriptorValues AguaLAbiDescriptorMemory AguaLAbiInitialize AguaLAbiTail AguaLAbiSetup
  AguaLAbiCall AguaLAbiCallerLayout AguaLAbiCallerMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiTrampolineInput.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem abi_trampoline_input t base size inputPointer pinPointer sp input pins target original ready :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original -> abiNeed t<=size ->
  SetupEntered t base inputPointer pinPointer input pins original ready ->
  TrampolineInput (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) [] sp target ready.
Proof.
  intros Check Call Need Entered.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Need) as Geometry.
  destruct (@setup_entered_fields t base inputPointer pinPointer input pins original ready (call_registers Call) Entered)
    as [Table [Fuel [Registers [Vectors [Layout [Memory [Descriptors Bytes]]]]]]].
  pose proof (call_region_fit Call) as RegionFit; pose proof (call_stack_fit Call) as StackFit.
  constructor.
  - rewrite Table,address_value; [reflexivity|lia].
  - rewrite Registers by discriminate; rewrite (call_stack Call),address_value; [reflexivity|lia].
  - exact (call_stack_room Call).
  - exact StackFit.
  - intros x X; split.
    + rewrite Bytes; eapply abi_initialized_caller_owned; eassumption.
    + eapply abi_caller_separation; eassumption.
  - intros x X; split.
    + rewrite Bytes; eapply abi_initialized_save_owned; eassumption.
    + destruct (abi_save_separation t base size inputPointer (List.length input) pinPointer (List.length pins) x Check Geometry X) as [Stack Arrays].
      split; [exact Stack|]; split; [exact Arrays|]. eapply abi_save_caller_separation; eassumption.
  - rewrite abi_table_size; pose proof (@abi_table_region_bound t base size inputPointer (List.length input) pinPointer (List.length pins) Check Geometry); lia.
  - pose proof (abi_descriptor_top _ _ Descriptors) as Top.
    unfold tableCell in Top; rewrite Z.add_0_r in Top; exact Top.
  - intros j J; cbn in J; lia.
  - reflexivity.
  - rewrite Bytes; eapply abi_initialized_return; eassumption.
Qed.
Print Assumptions abi_trampoline_input.
End AguaLAbiTrampolineInput.
